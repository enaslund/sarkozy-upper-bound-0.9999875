module

public import Supplement.PhysicalProductionSharpMain

/-! Two-tag summation for an averaged linear functional on the original, unfurled tensor
law. Both the choice bound and the sharp-first series retain their actual scalar remainders. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Function Sarkozy.TheoremC Sarkozy.Comparison Sarkozy.Structured Sarkozy.EnvelopeInputs
  Sarkozy.BlockFrame Sarkozy.BracketEnergy Sarkozy.DensityFibre Sarkozy.RecordExpansion
  Sarkozy.EnvelopeEnergiesPaper

/-- Averaging a fixed family of cut tests defines a linear functional of the whole tensor. -/
noncomputable def averagedCut {J Ω X : Type} [Fintype J] [Fintype Ω] [Fintype X]
    (μ : FiniteLaw J) (ν : FiniteLaw Ω) (Z : J → Ω → (reservedCut.Half → X) → ℝ) :
    SlotMeasure X →ₗ[ℝ] ℝ where
  toFun K := μ.expect (fun j => ν.expect (fun ω => reservedCut.form K (Z j ω) (Z j ω)))
  map_add' K K' := by simp only [ReflectionCut.form,LinearMap.add_apply,FiniteLaw.expect_add]
  map_smul' k K := by simp only [ReflectionCut.form,LinearMap.smul_apply,smul_eq_mul,FiniteLaw.expect_const_mul,RingHom.id_apply]

theorem averagedCut_abs_le {J Ω X : Type} [Fintype J] [Fintype Ω] [Fintype X]
    (μ : FiniteLaw J) (ν : FiniteLaw Ω) (Z : J → Ω → (reservedCut.Half → X) → ℝ) (K : SlotMeasure X) :
    |averagedCut μ ν Z K| ≤ μ.expect (fun j => ν.expect (fun ω => |reservedCut.form K (Z j ω) (Z j ω)|)) :=
  (μ.abs_expect_le _).trans (μ.expect_mono fun _ => ν.abs_expect_le _)

theorem productAt_averaged {T : Type} [Fintype T] [DecidableEq T] {X : T → Type}
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] {J Ω : Type} [Fintype J] [Fintype Ω]
    (μ : FiniteLaw J) (ν : FiniteLaw Ω) (N Q : ∀ b, SlotMeasure (X b))
    (Z : J → Ω → (reservedCut.Half → ∀ b, X b) → ℝ) (p : T → ℝ) (m b y e : ℝ) :
    RecordInduction.BlockClosing.ProductEnergyAt μ ν N Q Z p m b y e ↔
      averagedCut μ ν Z (tensorLaw fun j => N j + Q j) ≤ b*m*y*(∏ j, (1+p j))+e := Iff.rfl

theorem scale_le_of_filter {X : Type} [Fintype X] (f : X → ℝ) {T : ℝ} {x : X}
    (hx : x ∉ univ.filter (fun x => T < f x)) : f x ≤ T :=
  le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem masked_tensor_sum {T : Type} [Fintype T] [DecidableEq T] {X : T → Type}
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] (P : T → Prop) [DecidablePred P]
    (F : SlotMeasure (∀ b, X b) →ₗ[ℝ] ℝ) (N Q : ∀ b, SlotMeasure (X b)) :
    F (tensorLaw (fun b => N b + if P b then Q b else 0)) =
      ∑ f ∈ univ.filter (fun f : T → Bool => ∀ b, f b = true → P b),
        F (tensorLaw (fun b => if f b then Q b else N b)) := by
  classical
  rw [tensorLaw_add_eq_sum,map_sum,sum_filter]
  apply sum_congr rfl
  intro f _
  split_ifs with hf
  · apply congrArg F
    apply congrArg
    funext b
    cases hb : f b with
    | false => rfl
    | true => simp [hf b hb]
  · push Not at hf
    obtain ⟨b,hb,hn⟩ := hf
    rw [tensorLaw_eq_zero_of_factor _ b (by simp [hb,hn]),map_zero]

theorem sum_sharp_rem {X : Type} [Fintype X] [DecidableEq X] (s : Finset X) (w v x : X → ℝ) (r : ℝ) :
    ∑ i, w i*((if i ∈ s then v i else 0) + r*x i) =
      (∑ i ∈ s, w i*v i) + r*(∑ i, w i*x i) := by
  simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by ring)

theorem sum_sharp_remainders {F S T : Type} [Fintype F] [Fintype S] [Fintype T]
    (sf : Finset F) (ss : Finset S) (v w : F → S → T → ℝ)
    (hv : ∀ f s t, 0 ≤ v f s t) (hw : ∀ f s t, 0 ≤ w f s t) {r b c : ℝ} (hr : 0 ≤ r)
    (hb : ∀ t, ∑ f, ∑ s, v f s t ≤ b) (hc : ∀ t, ∑ f, ∑ s, w f s t ≤ c) :
    ∑ f ∈ sf, ∑ s ∈ ss, ∑ t, (v f s t + r*w f s t) ≤ (Fintype.card T : ℝ)*(b+r*c) := by
  let g f s t := v f s t + r*w f s t
  have hg f s t : 0 ≤ g f s t := add_nonneg (hv ..) (mul_nonneg hr (hw ..))
  have hfst : ∑ f ∈ sf, ∑ s ∈ ss, ∑ t, g f s t ≤ ∑ f, ∑ s, ∑ t, g f s t :=
    (sum_le_sum (fun f _ => sum_le_univ_sum_of_nonneg (fun s => sum_nonneg fun t _ => hg f s t))).trans
      (sum_le_univ_sum_of_nonneg (fun f => sum_nonneg fun s _ => sum_nonneg fun t _ => hg f s t))
  apply hfst.trans
  rw [sum_congr rfl (fun f _ => sum_comm (f := fun s t => g f s t)),sum_comm]
  refine (sum_le_sum (g := fun _ : T => b+r*c) fun t _ => ?_).trans_eq (by simp [mul_add])
  dsimp only [g]
  simp_rw [sum_add_distrib,← mul_sum]
  exact add_le_add (hb t) (mul_le_mul_of_nonneg_left (hc t) hr)

variable {a : ℝ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ b, NeZero (m₀ b)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {J : ℕ → Type} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)]
  {p : ∀ L, J L → ℕ} [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {Et : Type} [Fintype Et] [DecidableEq Et]
  (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ)

theorem sharp_piece_choice_price (Q : ∀ b, TheoremCBlock.AtomMeasure m₀ blk p L b)
    (F : SlotMeasure (∀ b, BlockFrame.BlockLabel m₀ blk p L b) →ₗ[ℝ] ℝ)
    (f : BlockAtom Bk J L → Bool) (σ : ∀ b, Option (D.FS.Ib L b)) (t : D.FS.Tag)
    {m : ℝ} (hm : 0 ≤ m) (e : (∀ b, HPiece D L b) → ℝ)
    (he : ∀ φ, (∀ b, hpieceCoef D L f σ t b (φ b) ≠ 0) →
      |F (tensorLaw fun b => hpieceK D L Q b (φ b))| ≤ (∏ b, hpieceG D L b (φ b))*m + e φ) :
    |F (tensorLaw (sharpPiece D L Q f σ))| ≤ m * tagWeight (D.FS.tag L) (D.FS.dprice L) (D.FS.vprice L)
      (fun b => if f b then 0 else D.GB.uprice L b) t σ + ∑ φ, sharpCoefficient D L t f σ φ * e φ := by
  classical
  let c := hpieceCoef D L f σ t
  let wt := sharpCoefficient D L t f σ
  let g := fun φ : (∀ b, HPiece D L b) => ∏ b, hpieceG D L b (φ b)
  have hT : F (tensorLaw (sharpPiece D L Q f σ)) =
      ∑ φ : (∀ b, HPiece D L b), (∏ b, c b (φ b)) * F (tensorLaw fun b => hpieceK D L Q b (φ b)) := by
    have hs := funext (hpieceSum_eq D L Q f σ t)
    rw [← hs,tensorLaw_sum,map_sum]
    apply sum_congr rfl
    intro φ _
    rw [tensorLaw_smul,map_smul,smul_eq_mul]
  have hmain : ∑ φ, wt φ * g φ ≤ tagWeight (D.FS.tag L) (D.FS.dprice L) (D.FS.vprice L)
        (fun b => if f b then 0 else D.GB.uprice L b) t σ := by
    dsimp only [wt,g,sharpCoefficient]
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun b x => |hpieceCoef D L f σ t b x| * hpieceG D L b x)]
    exact prod_le_prod₀ (fun b _ => sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (hpieceG_nonneg D L b x))
      (fun b _ => hpiece_weight_le D L f σ t b)
  have hterm (φ) :
      |(∏ b, c b (φ b)) * F (tensorLaw (fun b => hpieceK D L Q b (φ b)))| ≤ wt φ * (g φ * m + e φ) := by
    rw [abs_mul,Finset.abs_prod]
    by_cases hh : ∀ b, c b (φ b) ≠ 0
    · exact mul_le_mul_of_nonneg_left (he φ hh) (prod_nonneg fun b _ => abs_nonneg _)
    · push Not at hh
      obtain ⟨b,hb⟩ := hh
      have hz : wt φ = 0 := prod_eq_zero (mem_univ b) ((congrArg abs hb).trans abs_zero)
      change wt φ * _ ≤ _
      rw [hz,zero_mul,zero_mul]
  rw [hT]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun φ _ => hterm φ).trans ?_)
  calc _ = (∑ φ, wt φ * g φ)*m + ∑ φ, wt φ*e φ := by
             simp_rw [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
       _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_right hmain hm).trans_eq (mul_comm _ _)) (le_refl _)

theorem sharp_series_price (f : BlockAtom Bk J L → Bool) :
    Real.exp (∑ b, if f b then 0 else D.GB.uprice L b) *
      tagSeries (tagTotal (D.FS.tag L) (D.FS.dprice L)) (tagTotal (D.FS.tag L) (D.FS.vprice L)) ≤ D.GB.Rerr := by
  have hp := (sum_le_sum (s := univ) (g := D.GB.uprice L) (f := fun b => if f b then 0 else D.GB.uprice L b) fun b _ => by
    split_ifs
    · exact uprice_nonneg D L b
    · exact le_rfl).trans (sum_uprice_le D L)
  have hd (t) : 0 ≤ tagTotal (D.FS.tag L) (D.FS.dprice L) t := sum_nonneg fun b _ => sum_nonneg fun i _ => by
    split_ifs <;> first | exact D.dprice_nonneg L b i | exact le_rfl
  have hv (t) : 0 ≤ tagTotal (D.FS.tag L) (D.FS.vprice L) t := sum_nonneg fun b _ => sum_nonneg fun i _ => by
    split_ifs <;> first | exact D.vprice_nonneg L b i | exact le_rfl
  exact mul_le_mul (Real.exp_le_exp.mpr hp) (tagSeries_mono hd hv (D.FS.dT_total L) (D.FS.vT_total L))
    (tagSeries_nonneg hd hv) (Real.exp_nonneg _)

/-- The signed change from the positive Gram background is charged once at the actual
two-tag series, after taking the physical average. -/
theorem sharp_abs_difference_price (Q : ∀ b, TheoremCBlock.AtomMeasure m₀ blk p L b)
    (F : SlotMeasure (∀ b, BlockFrame.BlockLabel m₀ blk p L b) →ₗ[ℝ] ℝ)
    (f : BlockAtom Bk J L → Bool) {m : ℝ} (hm : 0 ≤ m)
    (e : (∀ b, Option (D.FS.Ib L b)) → ℝ)
    (he : ∀ σ, σ ≠ (fun _ => none) → ∀ t,
      |F (tensorLaw (sharpPiece D L Q f σ))| ≤ m * tagWeight (D.FS.tag L) (D.FS.dprice L) (D.FS.vprice L)
        (fun b => if f b then 0 else D.GB.uprice L b) t σ + e σ) :
    |F (tensorLaw (fun b => if f b then Q b else D.GB.N L b)) -
      F (tensorLaw (fun b => if f b then Q b else D.GB.N₀ L b))| ≤
        m * D.GB.Rerr + ∑ σ ∈ univ.filter (fun σ : (∀ b, Option (D.FS.Ib L b)) => σ ≠ fun _ => none), e σ := by
  classical
  let N := fun b => if f b then Q b else D.GB.N₀ L b
  let Δ := fun b (k : D.FS.Ib L b) => if f b then 0 else D.FS.κ' L b k - D.FS.κ L b k
  have hN : (fun b => if f b then Q b else D.GB.N L b) = fun b => N b + ∑ k, Δ b k := by
    funext b
    dsimp only [N,Δ,TheoremCBlock.GramBracket.N]
    cases f b <;> simp
  have hS := abs_sum_le_tagSeries (D.FS.tag L) (fun b k => D.dprice_nonneg L b k) (fun b k => D.vprice_nonneg L b k)
    (p := fun b => if f b then 0 else D.GB.uprice L b) (fun b => by split_ifs <;> first | exact le_rfl | exact uprice_nonneg D L b)
    hm (fun σ => F (tensorLaw (sharpPiece D L Q f σ))) e (fun σ hσ t _ => he σ hσ t)
  rw [hN,← map_sub,tensorLaw_add_sum_sub_eq,map_sum]
  refine hS.trans (add_le_add ?_ (le_refl _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (sharp_series_price D L f) hm

theorem sharp_difference_price (Q : ∀ b, TheoremCBlock.AtomMeasure m₀ blk p L b)
    (F : SlotMeasure (∀ b, BlockFrame.BlockLabel m₀ blk p L b) →ₗ[ℝ] ℝ)
    (f : BlockAtom Bk J L → Bool) {m : ℝ} (hm : 0 ≤ m)
    (e : (∀ b, Option (D.FS.Ib L b)) → ℝ)
    (he : ∀ σ, σ ≠ (fun _ => none) → ∀ t,
      |F (tensorLaw (sharpPiece D L Q f σ))| ≤ m * tagWeight (D.FS.tag L) (D.FS.dprice L) (D.FS.vprice L)
        (fun b => if f b then 0 else D.GB.uprice L b) t σ + e σ) :
    F (tensorLaw (fun b => if f b then Q b else D.GB.N L b)) -
      F (tensorLaw (fun b => if f b then Q b else D.GB.N₀ L b)) ≤
        m * D.GB.Rerr + ∑ σ ∈ univ.filter (fun σ : (∀ b, Option (D.FS.Ib L b)) => σ ≠ fun _ => none), e σ :=
  (le_abs_self _).trans (sharp_abs_difference_price D L Q F f hm e he)

end Sarkozy.RecordInduction.Production
