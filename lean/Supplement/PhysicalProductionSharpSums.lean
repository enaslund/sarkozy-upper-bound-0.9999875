module

public import Supplement.PhysicalProductionSharpTerms
public import Sarkozy.E1Closure.Paper

/-! Absolute variation of the complete signed first-stage expansion and its large-conductor
tail. Both estimates sum over all choices of increment and matching records at once. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Function Sarkozy.BlockFrame Sarkozy.TheoremC Sarkozy.Structured Sarkozy.EnvelopeInputs
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.DensityChain Sarkozy.DensityChain2
  Sarkozy.LargeSums Sarkozy.Comparison

variable {a : ℝ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ b, NeZero (m₀ b)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {J : ℕ → Type} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)]
  {p : ∀ L, J L → ℕ} [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {Et : Type} [Fintype Et] [DecidableEq Et]
  (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ)

/-- The absolute coefficient of one term in its two-tag expansion. -/
noncomputable def sharpCoefficient (t : D.FS.Tag) (f : BlockAtom Bk J L → Bool)
    (σ : ∀ b, Option (D.FS.Ib L b)) (φ : ∀ b, HPiece D L b) :=
  ∏ b, |hpieceCoef D L f σ t b (φ b)|

/-- Each actual piece belongs to at most one choice of the increment mask and record indices. -/
theorem sum_sharpCoefficient_le (t : D.FS.Tag) (φ : ∀ b, HPiece D L b) :
    ∑ f, ∑ σ, sharpCoefficient D L t f σ φ ≤ 1 := by
  let c := fun b y o => |coefAt D L t b y o (φ b)|
  have hs (f : BlockAtom Bk J L → Bool) :
      ∑ σ, sharpCoefficient D L t f σ φ = ∏ b, ∑ o, c b (f b) o := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun σ _ => prod_congr rfl fun b _ =>
      congrArg abs (hpieceCoef_eq D L f σ t b (φ b))
  rw [sum_congr rfl (fun f _ => hs f),← Fintype.prod_sum (fun b y => ∑ o, c b y o)]
  exact (prod_le_prod₀ (fun b _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun b _ =>
    sum_abs_coefAt_le D L t b (φ b))).trans_eq prod_const_one

/-- Sum over the choices of the expansion while retaining any desired test on its pieces. -/
theorem sum_sharp_choices_le (t : D.FS.Tag) (g : (∀ b, HPiece D L b) → ℝ) (hg : ∀ φ, 0 ≤ g φ) :
    ∑ f, ∑ σ, ∑ φ, sharpCoefficient D L t f σ φ * g φ ≤ ∑ φ, g φ := by
  have hswap (f : BlockAtom Bk J L → Bool) :
      ∑ σ, ∑ φ, sharpCoefficient D L t f σ φ * g φ = ∑ φ, ∑ σ, sharpCoefficient D L t f σ φ * g φ := sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  refine sum_le_sum fun φ _ => ?_
  simp_rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (sum_sharpCoefficient_le D L t φ) (hg φ)).trans_eq (one_mul _)

variable (Q : ∀ b, TheoremCBlock.AtomMeasure m₀ blk p L b)

/-- The cost of an unfurled signed piece in the error terms. -/
noncomputable def rawVariation (b : BlockAtom Bk J L) (x : HPiece D L b) :=
  totalVariation (lawDensity (hpieceK D L Q b x))

theorem variation_sub_le {X : Type} [Fintype X] [DecidableEq X] (A B : SlotMeasure X)
    (hA : IsPositiveRecord A) (hB : IsPositiveRecord B) :
    totalVariation (lawDensity (A-B)) ≤ mass A + mass B := by
  rw [← totalVariation_lawDensity_of_positive hA,← totalVariation_lawDensity_of_positive hB]
  unfold totalVariation
  rw [← sum_add_distrib]
  exact sum_le_sum fun z _ => abs_sub _ _

/-- The full raw local variation, with its fourth-root conductor weight, is summably
bounded by the same comparison data that price the folded terms. -/
theorem rawVariation_rankin_atom (hQ : ∀ b, IsPositiveRecord (Q b)) (q : BlockAtom Bk J L → ℝ)
    (hq : ∀ b, 0 ≤ q b) (b : BlockAtom Bk J L) :
    ∑ x, rawVariation D L Q b x * qf D L q b x ^ ((1:ℝ)/4) ≤
      (1 + q b ^ ((1:ℝ)/4) * atomPr D L Q b)^2 := by
  let r := q b ^ ((1:ℝ)/4)
  have hr : 0 ≤ r := Real.rpow_nonneg (hq b) _
  let u := ∑ k, mass (D.GB.κu L b k)
  let z := mass (Q b)
  let s := ∑ i, (mass (D.FS.κ' L b i) + mass (D.FS.κ L b i))
  let b₀ := ∑ i, D.FS.dconst L b i * mass (D.FS.κ L b i)
  have hu : 0 ≤ u := sum_nonneg fun k _ => TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.GB.κu_pos L b k).1
  have hz : 0 ≤ z := TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (hQ b).1
  have hs : 0 ≤ s := sum_nonneg fun i _ => add_nonneg
    (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ'_pos L b i).1)
    (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ_pos L b i).1)
  have hb : 0 ≤ b₀ := sum_nonneg fun i _ => mul_nonneg (D.FS.dconst_nonneg L b i)
    (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ_pos L b i).1)
  have he : atomPr D L Q b = u + z + (b₀+s) := by rw [atomPr,sum_add_distrib]
  have hrec (i : D.FS.Ib L b) :
      totalVariation (lawDensity (D.FS.κ' L b i - D.FS.κ L b i))*r +
          (mass (D.FS.κ' L b i)*r + mass (D.FS.κ L b i)*r) ≤
        (mass (D.FS.κ' L b i) + mass (D.FS.κ L b i))*(2*r) := by
    have h := mul_le_mul_of_nonneg_right (variation_sub_le _ _ (D.FS.κ'_pos L b i) (D.FS.κ_pos L b i)) hr
    linarith
  have hrec' := sum_le_sum (s := univ) fun i _ => hrec i
  rw [← sum_mul] at hrec'
  have hmu : totalVariation (lawDensity (D.R.law p L b)) = 1 :=
    (totalVariation_lawDensity_of_positive (isPositiveRecord_muLaw D L (D.S.p_prime L) b)).trans (mass_refLaw D L b)
  rw [sum_hpiece]
  simp only [rawVariation,hpieceK,qf,hpieceIsMu,↓reduceIte,Real.one_rpow,mul_one,Bool.false_eq_true,
    hmu,
    totalVariation_lawDensity_of_positive (D.GB.κu_pos L b _),totalVariation_lawDensity_of_positive (D.FS.κ_pos L b _),
    totalVariation_lawDensity_of_positive (D.FS.κ'_pos L b _),totalVariation_lawDensity_of_positive (hQ b)]
  change 1 + (∑ k, mass (D.GB.κu L b k)*r) +
    ((∑ i, (totalVariation (lawDensity (D.FS.κ' L b i - D.FS.κ L b i))*r +
      (mass (D.FS.κ' L b i)*r + mass (D.FS.κ L b i)*r))) + z*r) ≤ (1 + r*atomPr D L Q b)^2
  rw [← sum_mul,he]
  change 1 + u*r + (_ + z*r) ≤ (1+r*(u+z+(b₀+s)))^2
  change _ ≤ s*(2*r) at hrec'
  nlinarith only [hrec',mul_nonneg (add_nonneg hu hz) hr,mul_nonneg hb hr,sq_nonneg (r*(u+z+(b₀+s)))]

/-- Uniformly summable complete expansion, with a fourth-root conductor at every nonreference
atom and absolute variation at the genuine whole differences. -/
theorem rawVariation_rankin_product (ha : 0 ≤ a) (hQ : ∀ b, IsPositiveRecord (Q b))
    (hprice : ∀ b, mass (Q b) ≤ incPrice D L b) :
    ∏ b, (∑ x, rawVariation D L Q b x * qf D L (atomQR D L) b x ^ ((1:ℝ)/4)) ≤
      Real.exp (2*D.SM.bound) := by
  have h := prod_le_prod₀ (s := univ) (fun b _ => sum_nonneg fun x _ => mul_nonneg (totalVariation_nonneg _)
    (Real.rpow_nonneg (qf_nonneg D L (atomQR_nonneg D L) b x) _)) (fun b _ =>
      rawVariation_rankin_atom D L Q hQ _ (atomQR_nonneg D L) b)
  have h0 : 0 ≤ ∏ b, (1 + atomQR D L b ^ ((1:ℝ)/4) * atomPr D L Q b) := by
    refine prod_nonneg fun b _ => add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg (atomQR_nonneg D L b) _) ?_)
    unfold atomPr
    exact add_nonneg (add_nonneg (sum_nonneg fun k _ => TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.GB.κu_pos L b k).1)
      (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (hQ b).1)) (sum_nonneg fun i _ =>
        add_nonneg (mul_nonneg (D.FS.dconst_nonneg L b i) (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ_pos L b i).1))
          (add_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ'_pos L b i).1)
            (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ_pos L b i).1)))
  rw [prod_pow] at h
  refine h.trans ((pow_le_pow_left₀ h0 (prod_atomPr_le_exp D L ha Q
    (fun b => TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (hQ b).1) hprice) 2).trans_eq ?_)
  rw [two_mul,Real.exp_add,pow_two]

end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap

theorem intervalIncrement_positive (left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :
    IsPositiveRecord (intervalIncrement H left i L b) := by
  rcases intervalChange H left i L b with h|h|h
  · rw [h]; exact isPositiveRecord_wrapInc D L b
  · rw [h]; exact isPositiveRecord_envIncL D L b
  · rw [h]; exact isPositiveRecord_envIncR D L b

theorem intervalIncrement_raw_price (left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :
    mass (intervalIncrement H left i L b) ≤ LargeSums.incPrice D L b := by
  have ha : 0 ≤ decay := by norm_num [decay]
  rcases intervalChange H left i L b with h|h|h
  · rw [h]; exact LargeSums.mass_wrapInc_le D L ha b
  · rw [h]; exact LargeSums.mass_envIncL_le D L ha b
  · rw [h]; exact LargeSums.mass_envIncR_le D L ha b

theorem selectionVariation_eq_raw (L : ℕ) (Q : ∀ b, TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (φ : ∀ b, HPiece D L b) :
    selectionVariation L (hTermAtoms D L φ) (fun b => hpieceK D L Q b (φ b)) =
      ∏ b, rawVariation D L Q b (φ b) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun b => b ∈ hTermAtoms D L φ)]
  have hout : ∏ b : {b // b ∉ hTermAtoms D L φ}, rawVariation D L Q b.1 (φ b.1) = 1 := by
    refine prod_eq_one fun b _ => ?_
    rw [eq_mu_of_not_mem_hTermAtoms D L φ b.1 b.2]
    exact (totalVariation_lawDensity_of_positive
      (isPositiveRecord_muLaw D L ((productionData H).S.p_prime L) b.1)).trans (LargeSums.mass_refLaw D L b.1)
  rw [hout,mul_one]
  unfold selectionVariation rawVariation totalVariation
  exact prod_congr (congrArg (fun i => @Finset.univ _ i) (Subsingleton.elim _ _)) (fun _ _ => rfl)

/-- The complete expansion's density-comparison errors have uniformly summable raw variation.
This also covers increments on every small square-clique prime. -/
theorem production_sharp_record_error_sum (L : ℕ) (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (hQ : ∀ b,IsPositiveRecord (Q b)) (hpr : ∀ b,mass (Q b) ≤ LargeSums.incPrice D L b) (t : (productionData H).FS.Tag) :
    ∑ f, ∑ σ, ∑ φ, sharpCoefficient D L t f σ φ *
      selectionVariation L (hTermAtoms D L φ) (fun b => hpieceK D L Q b (φ b)) ≤ Real.exp (2*(productionData H).SM.bound) := by
  classical
  simp_rw [selectionVariation_eq_raw H L Q]
  have h := sum_sharp_choices_le D L t (fun φ => ∏ b, rawVariation D L Q b (φ b))
    (fun _ => prod_nonneg fun b _ => totalVariation_nonneg _)
  rw [← Fintype.prod_sum] at h
  refine h.trans ((prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => totalVariation_nonneg _) ?_).trans
    (rawVariation_rankin_product D L Q (by norm_num [decay]) hQ hpr))
  intro b _
  apply sum_le_sum
  intro x _
  apply le_mul_of_one_le_right (totalVariation_nonneg _)
  apply Real.one_le_rpow _ (by norm_num)
  unfold LargeSums.qf
  split_ifs
  · exact le_rfl
  · exact Sarkozy.E1Closure.one_le_atomQR D L b

theorem production_sharp_error_sum (left : Bool) (i : IntervalChoice) (L : ℕ) (t : (productionData H).FS.Tag) :
    let Q := intervalIncrement H left i L
    ∑ f, ∑ σ, ∑ φ, sharpCoefficient D L t f σ φ *
      selectionVariation L (hTermAtoms D L φ) (fun b => hpieceK D L Q b (φ b)) ≤ Real.exp (2*(productionData H).SM.bound) :=
  production_sharp_record_error_sum H L _ (intervalIncrement_positive H left i L)
    (intervalIncrement_raw_price H left i L) t

/-- The original squarefree conductor test on sharp-first pieces. -/
noncomputable def sharpConductor (L : ℕ) (φ : ∀ b, HPiece D L b) : ℝ :=
  ∏ b, LargeSums.qf D L (LargeSums.atomQR D L) b (φ b)

theorem sharpConductor_eq (L : ℕ) (φ : ∀ b, HPiece D L b) :
    sharpConductor H L φ =
      ∏ b, ((if b ∈ hTermAtoms D L φ then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ) := by
  unfold sharpConductor
  apply prod_congr rfl
  intro b _
  cases hx : hpieceIsMu D L b (φ b) <;> simp [LargeSums.qf,hTermAtoms,hx,LargeSums.atomQR]
  rfl

/-- The large-conductor tail of the unfolded signed variation costs the fourth-root Rankin
factor, uniformly in the choice of the two-tag expansion. -/
theorem production_sharp_record_large_variation (L : ℕ) (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (hQ : ∀ b,IsPositiveRecord (Q b)) (hpr : ∀ b,mass (Q b) ≤ LargeSums.incPrice D L b)
    (t : (productionData H).FS.Tag) {T : ℝ} (hT : 0 < T) :
    ∑ f, ∑ σ, ∑ φ ∈ univ.filter (fun φ => T < sharpConductor H L φ), sharpCoefficient D L t f σ φ *
      selectionVariation L (hTermAtoms D L φ) (fun b => hpieceK D L Q b (φ b)) ≤
        T^(-((1:ℝ)/4)) * Real.exp (2*(productionData H).SM.bound) := by
  classical
  let V := fun φ : (∀ b, HPiece D L b) => ∏ b, rawVariation D L Q b (φ b)
  have hv (φ) : 0 ≤ V φ := prod_nonneg fun b _ => totalVariation_nonneg _
  let g := fun φ => if T < sharpConductor H L φ then V φ else 0
  have hg (φ) : 0 ≤ g φ := by
    dsimp only [g]
    split_ifs
    · exact hv φ
    · exact le_rfl
  have h := sum_sharp_choices_le D L t g hg
  dsimp only [g] at h
  simp_rw [mul_ite,mul_zero,← sum_filter] at h
  simp_rw [selectionVariation_eq_raw H L Q]
  refine h.trans ((SharpSums.sum_large_pieces_le (rawVariation D L Q) (LargeSums.qf D L (LargeSums.atomQR D L))
    (fun _ _ => totalVariation_nonneg _) (LargeSums.qf_nonneg D L (LargeSums.atomQR_nonneg D L)) hT).trans ?_)
  exact mul_le_mul_of_nonneg_left (rawVariation_rankin_product D L Q (by norm_num [decay])
    hQ hpr) (Real.rpow_nonneg hT.le _)

theorem production_sharp_large_variation (left : Bool) (i : IntervalChoice) (L : ℕ)
    (t : (productionData H).FS.Tag) {T : ℝ} (hT : 0 < T) :
    let Q := intervalIncrement H left i L
    ∑ f, ∑ σ, ∑ φ ∈ univ.filter (fun φ => T < sharpConductor H L φ), sharpCoefficient D L t f σ φ *
      selectionVariation L (hTermAtoms D L φ) (fun b => hpieceK D L Q b (φ b)) ≤
        T^(-((1:ℝ)/4)) * Real.exp (2*(productionData H).SM.bound) :=
  production_sharp_record_large_variation H L _ (intervalIncrement_positive H left i L)
    (intervalIncrement_raw_price H left i L) t hT

end Sarkozy.RecordInduction.Selected.Repair
