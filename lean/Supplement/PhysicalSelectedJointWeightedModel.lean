module

public import Supplement.PhysicalProductionSharpPrice
public import Supplement.PhysicalSelectedJointWeightedFold

/-! The selected-label square-step estimate for a positive measure with an
arbitrary unnormalized mixed-moment constant. The reference outside is the
physical tensor law of the production theorem. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.Structured Sarkozy.EnvelopeInputs Sarkozy.DensityMoments Sarkozy.DensityUpgrade
  Sarkozy.DensityFibre Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.BlockFrame

/-- An unnormalized selected measure can carry its own moment coefficient,
including the L² norm of a weight on a physically copied fold chamber. -/
def SelectedWeightMoment {X : Type} [Fintype X] [Nonempty X] (ρ : (Slot → X) → ℝ) (q R : ℝ) : Prop :=
  ∀ f : Slot → X → ℝ, |∑ z, |ρ z| * ∏ v,f v (z v)| ≤ R * ∏ v,(FiniteLaw.uniform X).lpNorm q (f v)

variable {a : ℝ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ b, NeZero (m₀ b)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {T : ℕ → Type} [∀ L, Fintype (T L)] [∀ L, DecidableEq (T L)]
  {p : ∀ L, T L → ℕ} [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] [DecidableEq P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {Et : Type} [Fintype Et] [DecidableEq Et]

omit [DecidableEq P] in
/-- The outside physical Hölder estimate uses only the joint mixed moment
of the selected density, allowing arbitrary dependence among its coordinates. -/
theorem weighted_selected_fibre_model (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ)
    (φ : ∀ b, HPiece D L b) {θ R Pr : ℝ} (hθ : 0<θ) (hR : 0≤R)
    (G : Slot → (∀ b,BlockLabel m₀ blk p L b) → ℝ)
    (ρ : (Slot → (b : {b // b∈hTermAtoms D L φ}) → BlockLabel m₀ blk p L b.val) → ℝ)
    (hm : SelectedWeightMoment ρ (72/θ) R) (hp : HFibrePrice D L φ G θ Pr) :
    |∑ z, ρ z * multilinearIntegral (signedIntegral (hTermOutside D L φ).weight)
      (fun v w => G v (joinLabels (hTermAtoms D L φ) (z v) w))| ≤ R*Pr := by
  obtain ⟨av,bv,ha,hb,hZ,hPr⟩ := hp
  let E := hTermAtoms D L φ
  let S := hTermSharp D L φ
  let μ := hTermOutside D L φ
  let e := splitPoint (Xa := fun b : {b // b∈E} => BlockLabel m₀ blk p L b.val) S
  let f (v : Slot) (z : ∀ b : {b // b ∈ E}, BlockLabel m₀ blk p L b.val) := av v (e z).1 (e z).2
  let g (z : Slot → ∀ b : {b // b∈E},BlockLabel m₀ blk p L b.val) :=
    multilinearIntegral (signedIntegral μ.weight) (fun v w => G v (joinLabels E (z v) w))
  have hpt (z) : |g z| ≤ (∏ v,bv v) * ∏ v,(f v (z v))^(θ/72) := by
    have H := (hTermOutside_holder D L φ).2 (fun v w => G v (joinLabels E (z v) w))
    rw [card_slot_real] at H
    apply H.trans
    rw [←prod_mul_distrib]
    apply prod_le_prod₀ (fun v _ => Real.rpow_nonneg ((hTermOutside_holder D L φ).1 _) _)
    intro v _
    have hh := hZ v (e (z v)).1 (e (z v)).2
    have he : joinLabels (hTermSharp D L φ) (e (z v)).1 (e (z v)).2 = z v := join_sel_rest S _
    rw [he] at hh
    exact hh
  have hmean (v : Slot) : (FiniteLaw.uniform _).expect (f v) = coupledMean
      (fun q : HSharpLabels D L φ × HSpecLabels D L φ => av v q.1 q.2) := by
    rw [coupledMean,←FiniteLaw.expect_uniform]
    exact DensityMoments.expect_uniform_equiv e (fun q => av v q.1 q.2)
  have hmix := hm (fun v x => (f v x)^(θ/72))
  have hh (v : Slot) : (FiniteLaw.uniform _).lpNorm (72/θ) (fun x => (f v x)^(θ/72)) =
      coupledMean (fun q : HSharpLabels D L φ × HSpecLabels D L φ => av v q.1 q.2)^(θ/72) :=
    (lpNorm_rpow_div hθ (f v) (fun x => ha v (e x).1 (e x).2)).trans (congrArg (· ^ (θ/72)) (hmean v))
  have hmix0 := hmix.trans_eq (congrArg (R * ·) (prod_congr rfl fun v _ => hh v))
  change |∑ z,ρ z*g z| ≤ R*Pr
  calc _ ≤ ∑ z,|ρ z| *|g z| := by simpa only [abs_mul] using (abs_sum_le_sum_abs (fun z => ρ z*g z) univ)
       _ ≤ ∑ z,|ρ z| *((∏ v,bv v)*∏ v,(f v (z v))^(θ/72)) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (abs_nonneg _)
       _ = (∏ v,bv v)*(∑ z,|ρ z| *∏ v,(f v (z v))^(θ/72)) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
       _ ≤ (∏ v,bv v)*(R*∏ v,coupledMean (fun q : HSharpLabels D L φ × HSpecLabels D L φ => av v q.1 q.2)^(θ/72)) :=
         mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmix0) (prod_nonneg fun v _ => hb v)
       _ ≤ R*Pr := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hPr hR

omit [DecidableEq P] in
/-- Carry the full selected moment constant through the actual outside Hölder
inequality and the physical price of the square-step slot fibres. -/
theorem weighted_fibre_model (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ)
    (φ : ∀ b, HPiece D L b) (Q : ∀ b,TheoremCBlock.AtomMeasure m₀ blk p L b)
    {θ R Pr : ℝ} (hθ : 0<θ) (hR : 0≤R) (G : Slot → (∀ b,BlockLabel m₀ blk p L b) → ℝ)
    (hm : SelectedWeightMoment (selectedWeight (hTermAtoms D L φ) (fun b => hpieceK D L Q b (φ b))) (72/θ) R)
    (hp : HFibrePrice D L φ G θ Pr) :
    |multilinearIntegral (tensorLaw (fun b => hpieceK D L Q b (φ b))) G| ≤ R*Pr := by
  let E := hTermAtoms D L φ
  let K b := hpieceK D L Q b (φ b)
  rw [multilinearIntegral_tensorLaw_eq_structuredEnergy E K (hTermOutside D L φ)
    (hTermOutside_weight D L Q φ) (FiniteLaw.uniform Unit) G]
  simp only [structuredEnergy,FiniteLaw.expect_const]
  exact weighted_selected_fibre_model D L φ hθ hR G _ hm hp

end Sarkozy.RecordInduction.Production
