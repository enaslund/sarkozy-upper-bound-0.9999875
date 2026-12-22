module

public import Supplement.PhysicalCliqueSixQueries

/-! The paper's asymmetric six-query deletion as a CP4 atom. -/
@[expose] public section
namespace Sarkozy.RecordInduction.PaperClique
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
open Finset Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.CliqueDeletion Sarkozy.DensityMoments
open Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.RecordExpansion
open Sarkozy.ComparisonLawPaper Sarkozy.UpperComparison

variable {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
variable (μ : FiniteLaw (Slot → Z)) (G : (Slot → Z) → Prop) [DecidablePred G]

omit [DecidableEq Z] [Nonempty Z] in
private theorem retained_eq {a : ℝ} (ha : eventMass μ G = a) (hlt : a < 1) (z : Slot → Z) :
    (1-a)*(nu μ G (ha.trans_lt hlt)).weight z = μ.weight z - restrictW μ G z := by
  rw [nu_weight,ha,mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne'),restrictW]
  split_ifs <;> simp

omit [DecidableEq Z] in
private theorem retained_uniform {a : ℝ} (ha : eventMass μ G = a) (hlt : a < 1)
    (hu : HasUniformMarginals μ) (hk : HasUniformMarginals (kappa μ G)) :
    HasUniformMarginals (nu μ G (ha.trans_lt hlt)) := by
  intro v f
  have h0 : 1-eventMass μ G ≠ 0 := sub_ne_zero.mpr (ha.trans_lt hlt).ne'
  apply mul_left_cancel₀ h0
  change (1-eventMass μ G) * ∑ z, (nu μ G _).weight z * f (z v) = _
  rw [mul_sum]
  simp_rw [←mul_assoc,nu_decomp]
  simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
  change μ.expect (fun z => f (z v)) - eventMass μ G * (kappa μ G).expect (fun z => f (z v)) = _
  rw [hu v f,hk v f]
  ring

omit [DecidableEq Z] [Nonempty Z] in
private theorem retained_change {a : ℝ} (ha : eventMass μ G = a) (hlt : a < 1) :
    (1-a) • signedIntegral (nu μ G (ha.trans_lt hlt)).weight - signedIntegral μ.weight =
      -signedIntegral (restrictW μ G) := by
  apply LinearMap.ext
  intro f
  change (1-a)*(∑ z, (nu μ G _).weight z*f z) - ∑ z, μ.weight z*f z = -(∑ z, restrictW μ G z*f z)
  rw [mul_sum,←sum_sub_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro z _
  rw [←mul_assoc,retained_eq μ G ha hlt]
  ring

section Transport

variable {lam lam' : SlotMeasure Z} {acc : Z → Z → Prop} {E : Type} {qs : Queries E}
  (A : AtomComparison lam acc qs)

/-- The unnormalized weight of the comparison mixture at one tuple. -/
noncomputable def mixtureWeight (z : Slot → Z) : ℝ :=
  ∑ i : A.I, (A.c i*A.w i)*(A.law i).weight z

/-- The physical sum of both signed envelopes on this atom. -/
noncomputable def envelopeSum : SlotMeasure Z :=
  ∑ t : A.T, (A.πt t .sym • A.D t .sym + A.πt t .skew • A.D t .skew)

theorem mixtureWeight_congrLam (h : lam = lam') (z : Slot → Z) :
    mixtureWeight (A.congrLam h) z = mixtureWeight A z := rfl

theorem envelopeSum_congrLam (h : lam = lam') :
    envelopeSum (A.congrLam h) = envelopeSum A := rfl

end Transport

variable {B : Type} [DecidableEq B] (blockOf : PaperJ0 → B) (q : PrefixCoord)
local notation "p" => Subtype.val (Subtype.val q)
local notation "Y" => AtomLabel paperM0 (paperAtomMap blockOf) (Sum.inl q)
local notation "P" => prefixAtomLaw blockOf q
local notation "Q" => MainAnchor.paperQueries
local notation "C" => cliqueDeletion blockOf q
local notation "η" => prefixEta digitPairs

/-- The exact large-prime accepted measure is μ restricted to the complement
of the six actual equalities. Both signed records use the same diagonal. -/
noncomputable def largeAtom (hp : 2^16 ≤ p) :
    AtomComparison (signedIntegral (P).weight) (paperPrefixAccepted blockOf (.inl q)) Q where
  I := Unit
  c _ := 1
  w _ := 1-η
  law _ := nu P (queryEq Q) ((query_mass blockOf q hp).trans_lt (prefixEta_lt_one _ (by decide)))
  w_pos _ := sub_pos.mpr (prefixEta_lt_one _ (by decide))
  mass_pos := by simp only [univ_unique,sum_singleton,one_mul]; exact sub_pos.mpr (prefixEta_lt_one _ (by decide))
  accept _ z hz j := by
    rw [nu_weight] at hz
    have hq : ¬queryEq Q z := fun h => hz (by simp [h])
    exact prefixAtomLaw_accept_query blockOf q z (fun h => hz (by simp [hq,h])) hq j
  unif _ := by
    exact retained_uniform P (queryEq Q) (query_mass blockOf q hp) (prefixEta_lt_one _ (by decide))
      (prefixAtom_unif blockOf q) (kappa_unif P (queryEq Q) (prefixAtom_unif blockOf q)
        (prefixAtomLaw_add blockOf q) (fun c z => by unfold queryEq; simp only [add_left_inj]))
  T := Unit
  Δ _ := -signedIntegral (restrictW P (queryEq Q))
  change := by
    simp only [univ_unique,sum_singleton,one_mul]
    exact retained_change P (queryEq Q) (query_mass blockOf q hp) (prefixEta_lt_one _ (by decide))
  D _ _ := (C).env
  D_prob _ _ := (envelope_of_law reservedCut (C).κ (C).κ_unif).1
  D_diag _ _ := (envelope_of_law reservedCut (C).κ (C).κ_unif).2.1
  D_unif _ _ := (envelope_of_law reservedCut (C).κ (C).κ_unif).2.2
  πt _ _ := η
  πt_nonneg _ _ := prefixEta_nonneg _
  bracket _ := query_brackets blockOf q hp

/-- On the independent-draw range the paper uses the unsymmetrized event.
The earlier reflection-closed comparison remains available on both ranges. -/
noncomputable def chosen (six : Bool) :
    AtomComparison (signedIntegral (P).weight) (paperPrefixAccepted blockOf (.inl q)) Q :=
  if h : six = true ∧ 2^16 ≤ p then largeAtom blockOf q h.2 else (C).toAtom (prefixAtom_unif blockOf q)

noncomputable def symWeight (six : Bool) : ℝ :=
  if six = true ∧ 2^16 ≤ p then η else (C).ω

noncomputable def skewWeight (six : Bool) : ℝ :=
  if six = true ∧ 2^16 ≤ p then η else 0

theorem weights_nonneg (six : Bool) : 0 ≤ symWeight blockOf q six ∧ 0 ≤ skewWeight q six := by
  unfold symWeight skewWeight
  by_cases h : six = true ∧ 2^16 ≤ p
  · simp only [h,ite_true,and_self]; exact prefixEta_nonneg _
  · simp only [h,ite_false,le_refl,and_true]; exact (C).ω_nonneg

/-- The sum of both unpriced costs fits the original prefix reserve. -/
theorem weights_le (six : Bool) : symWeight blockOf q six + skewWeight q six ≤ 12/2^digitPairs := by
  unfold symWeight skewWeight
  by_cases h : six = true ∧ 2^16 ≤ p
  · simp only [ite_eq_left h]
    have H := add_le_add (prefixEta_le digitPairs) (prefixEta_le digitPairs)
    exact H.trans_eq (by ring)
  · simp only [h,ite_false,add_zero]; exact cliqueDeletion_ω_le blockOf q

theorem chosen_prices (six : Bool) (r : ℝ) :
    (chosen blockOf q six).sprice r = symWeight blockOf q six*r ∧
    (chosen blockOf q six).aprice r = skewWeight q six*r := by
  unfold chosen symWeight skewWeight
  by_cases h : six = true ∧ 2^16 ≤ p
  · simp only [dite_eq_left h,ite_eq_left h]
    constructor <;> change (∑ _ : Unit, η*r) = _ <;> rw [univ_unique,sum_singleton]
  · simp only [dite_eq_right h,ite_eq_right h,DeletionInputs.toAtom_sprice,DeletionInputs.toAtom_aprice,zero_mul,and_self]

theorem chosen_prices_congrLam (six : Bool) (r : ℝ) {lam : SlotMeasure Y}
    (h : signedIntegral (P).weight = lam) :
    ((chosen blockOf q six).congrLam h).sprice r = symWeight blockOf q six*r ∧
    ((chosen blockOf q six).congrLam h).aprice r = skewWeight q six*r := by
  rw [AtomComparison.congrLam_sprice,AtomComparison.congrLam_aprice]
  exact chosen_prices blockOf q six r

/-- Matching and wrapping use the same diagonal for both signs. -/
theorem chosen_envelope (six : Bool) :
    let A := chosen blockOf q six
    (∑ t : A.T, (A.πt t .sym • A.D t .sym + A.πt t .skew • A.D t .skew)) =
      (symWeight blockOf q six + skewWeight q six) • (C).env := by
  let total (A : AtomComparison (signedIntegral (P).weight) (paperPrefixAccepted blockOf (.inl q)) Q) :=
    ∑ t : A.T, (A.πt t .sym • A.D t .sym + A.πt t .skew • A.D t .skew)
  change total (chosen blockOf q six) = _
  unfold chosen symWeight skewWeight
  by_cases h : six = true ∧ 2^16 ≤ p
  · simp only [dite_eq_left h,ite_eq_left h]
    change (∑ _ : Unit, (η • (C).env + η • (C).env)) = _
    rw [univ_unique,sum_singleton,add_smul]
  · simp only [dite_eq_right h,ite_eq_right h,add_zero]
    dsimp only [total,DeletionInputs.toAtom,DeletionInputs.piT]
    rw [univ_unique,sum_singleton,zero_smul,add_zero]

theorem small_agreement (hp : p < 2^16) (z : Slot → Y) (hz : (P).weight z ≠ 0) :
    symQueryEq Q z ↔ queryEq Q z := by
  unfold prefixAtomLaw singletonAtomLaw at hz
  obtain ⟨u,hu,rfl⟩ := exists_of_map_weight_ne_zero _ _ hz
  change symQueryEq Q (labelMap blockOf q u) ↔ queryEq Q (labelMap blockOf q u)
  rw [symQueryEq_labelMap,query_labelMap]
  exact prefixLaw_symQueryEq_iff _ hp hu

/-- The exact weight left by the selected comparison at every prefix prime,
on the original atom alphabet. The equality also holds off the reference support. -/
theorem chosen_weight (z : Slot → Y) :
    let A := chosen blockOf q true
    (∑ i : A.I, (A.c i*A.w i)*(A.law i).weight z) = if queryEq Q z then 0 else (P).weight z := by
  by_cases hp : 2^16 ≤ p
  · rw [chosen,dite_eq_left (And.intro rfl hp)]
    change (∑ _ : Unit, (1*(1-η))*(nu P (queryEq Q) ((query_mass blockOf q hp).trans_lt (prefixEta_lt_one _ (by decide)))).weight z) = _
    rw [univ_unique,sum_singleton,one_mul,nu_weight,query_mass blockOf q hp,
      mul_div_cancel₀ _ (sub_ne_zero.mpr (prefixEta_lt_one _ (by decide)).ne')]
  · rw [chosen,dite_eq_right (fun (h : true=true ∧ 2^16≤p) => hp h.2)]
    dsimp only [DeletionInputs.toAtom,cliqueDeletion,ofEvent]
    rw [univ_unique,sum_singleton,one_mul,nu_weight,
      mul_div_cancel₀ _ (sub_ne_zero.mpr ((prefixAtomLaw_mass_le blockOf q).trans_lt twelve_div_lt_one).ne')]
    by_cases hz : (P).weight z = 0
    · simp only [hz,ite_self]
    · simp only [small_agreement blockOf q (lt_of_not_ge hp) z hz]

theorem chosen_weight_congrLam (z : Slot → Y) {lam : SlotMeasure Y}
    (h : signedIntegral (P).weight = lam) :
    mixtureWeight ((chosen blockOf q true).congrLam h) z = if queryEq Q z then 0 else (P).weight z := by
  rw [mixtureWeight_congrLam]
  exact chosen_weight blockOf q z

theorem chosen_envelope_congrLam (six : Bool) {lam : SlotMeasure Y}
    (h : signedIntegral (P).weight = lam) :
    envelopeSum ((chosen blockOf q six).congrLam h) =
      (symWeight blockOf q six + skewWeight q six) • (C).env := by
  rw [envelopeSum_congrLam]
  exact chosen_envelope blockOf q six

end Sarkozy.RecordInduction.PaperClique
