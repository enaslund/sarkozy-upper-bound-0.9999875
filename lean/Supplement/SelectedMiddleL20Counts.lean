module

public import Supplement.SelectedMiddleL20Completions

/-! Normalize the physical chamber-completion count and extract the loss from
deleting odd cores that meet the six even labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.Variance

variable {p : ℕ} [Fact p.Prime]
abbrev Space (p : ℕ) [Fact p.Prime] := CoreT (ZMod p)×PairT (ZMod p)
variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def scale (p : ℕ) [Fact p.Prime] : ℝ :=
  ((Fintype.card (CoreT (ZMod p)):ℝ)*((p-4)*(p-5)))⁻¹*(2:ℝ)^16

private theorem row (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) (x : Space p) :
    (halfLaw h6).expect (K0 x)=scale p*count x := by
  unfold scale FiniteLaw.expect
  rw [mul_assoc,←raw_total (JointRows.PaleyGauss.chi_neg_one h3) x,mul_sum]
  apply sum_congr rfl; intro y _
  rw [halfLaw_weight,ZMod.card]
  by_cases h : Avoid y <;> simp [h]

theorem raw_mass (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) :
    L20Cap.Z0 h6=scale p*(halfLaw h6).expect (fun x => (count x:ℝ)) := by
  rw [L20Cap.Z0,kernelForm_apply,←FiniteLaw.expect_const_mul]
  simp only [one_mul,mul_one]
  exact FiniteLaw.expect_congr _ (fun x => row h3 h6 x)

theorem normalized_row (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) (x : Space p) :
    recOp (halfLaw h6) (cutT h6) (fun _ => 1) x =
      (count x:ℝ)/(halfLaw h6).expect (fun y => (count y:ℝ)) := by
  unfold recOp cutT
  simp only [mul_one,div_eq_mul_inv,FiniteLaw.expect_mul_const]
  rw [row h3 h6,raw_mass h3 h6,←div_eq_mul_inv,←div_eq_mul_inv]
  have hp : (6:ℝ)≤p := by rw [ZMod.card] at h6; exact_mod_cast h6
  have hC : (0:ℝ)<Fintype.card (CoreT (ZMod p)) := by exact_mod_cast Fintype.card_pos
  apply mul_div_mul_left
  have h4 : (0:ℝ)<p-4 := by linarith
  have h5 : (0:ℝ)<p-5 := by linarith
  unfold scale; positivity

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem forbidden_size (x : Space p) (e : PairT (ZMod p)) : (forbidden x e).card≤6 := by
  unfold forbidden
  exact (card_union_le _ _).trans ((Nat.add_le_add (card_image_le) (card_image_le)).trans (by decide))

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
/-- Per-label atom bounds on the actual odd completions give the claimed
relative count after all forbidden even labels are removed. -/
theorem available_bounds {a : ℝ} (ha : 0≤a) (x : Space p) (e : PairT (ZMod p))
    (h : ∀ i v, (((odd x.2).filter fun C => C.val i=v).card:ℝ)≤a*(odd x.2).card) :
    (1-24*a)*(odd x.2).card≤(available x e).card ∧ (available x e).card≤(odd x.2).card := by
  classical
  have B := union_bound_avoid (odd x.2) (fun i C => C.val i) (forbidden x e) h
  have he : 1-24*a≤1-4*((forbidden x e).card:ℝ)*a := by
    have h6 : ((forbidden x e).card:ℝ)≤6 := by exact_mod_cast forbidden_size x e
    linarith only [mul_le_mul_of_nonneg_right h6 ha]
  exact ⟨(mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans B,card_le_card (filter_subset _ _)⟩

theorem count_bounds (h3 : p%4=3) {a : ℝ} (ha : 0≤a) (b : PairT (ZMod p)) (x : Space p)
    (h : ∀ i v, (((odd x.2).filter fun C => C.val i=v).card:ℝ)≤a*(odd x.2).card) :
    (1-24*a)*(odd b).card*(even x).card≤(count x:ℝ) ∧
    (count x:ℝ)≤(odd b).card*(even x).card := by
  classical
  unfold count
  push_cast
  rw [←odd_card (JointRows.PaleyGauss.chi_neg_one h3) x.2 b]
  constructor
  · exact (sum_le_sum (s := even x) (fun e _ => (available_bounds ha x e h).1)).trans_eq' (by
      simp only [sum_const,nsmul_eq_mul]; ring)
  · refine (sum_le_sum (s := even x) (fun e _ => Nat.cast_le.mpr (available_bounds ha x e h).2)).trans_eq ?_
    simp only [sum_const,nsmul_eq_mul]; ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions
