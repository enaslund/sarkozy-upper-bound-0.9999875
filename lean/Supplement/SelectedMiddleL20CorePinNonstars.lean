module

public import Sarkozy.SpectralC.StarProductCube
public import Sarkozy.Cuts.NormSums

/-! The 46 nonstar masks of the pinned 3-by-2 rectangle in Section 20b.
The two independent private input labels are restricted off the diagonal,
and the three remaining core labels are distinct on physical support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel

abbrev Mask := Finset (Fin 3)×Finset (Fin 3)

/-- A column of a mask is its subset of the three unpinned core labels.
A nonstar uses both private input coordinates and at least two outputs. -/
def nonstars : Finset Mask := univ.filter (fun M => M.1.Nonempty ∧ M.2.Nonempty ∧ 2≤(M.1∪M.2).card)

theorem nonstars_size : nonstars.card=46 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- An individual mask on the physical distinct-core support. -/
noncomputable def masked (M : Mask) (G : ZMod p→ZMod p→ℝ) (x : Fin 3→ZMod p) :=
  if Function.Injective x then starProduct M.1 M.2 G x else 0

/-- A restricted matching, path or four-cycle costs 2q. -/
theorem mask_energy (hp2 : p≠2) (four : Target.FourCycle) {M : Mask} (hM : M∈nonstars)
    (G : ZMod p→ZMod p→ℝ) (hd : ∀ s,G s s=0) :
    (cube p (Fin 3)).expect (fun x => masked M G x^2) ≤
      4*(p:ℝ)⁻¹^2*(fieldLaw p).expect (fun u => (fieldLaw p).expect (fun v => G u v^2)) := by
  obtain ⟨hS,hT,hN⟩ := (mem_filter.mp hM).2
  have hf := (fieldLaw p).expect_nonneg (fun u => (fieldLaw p).expect_nonneg (fun v => sq_nonneg (G u v)))
  by_cases hs : M.1=M.2
  · rw [←hs,union_self] at hN
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1<M.1.card)
    apply le_trans _ (starProduct_equal_sq four hp2 M.1 hi hj hij G hd)
    apply FiniteLaw.expect_mono; intro x
    unfold masked
    by_cases hx : Function.Injective x
    · rw [ite_eq_left hx,ite_eq_right (fun h => hij (hx h)),←hs]
    · rw [ite_eq_right hx,zero_pow (by decide : 2≠0)]; exact sq_nonneg _
  · apply le_trans _ ((starProduct_distinct_sq hp2 M.1 M.2 hS hT hs G).trans ?_)
    · apply FiniteLaw.expect_mono; intro x; unfold masked
      split_ifs <;> first | exact le_rfl | simpa only [zero_pow (by decide : 2≠0)] using sq_nonneg _
    · have a := mul_nonneg (sq_nonneg ((p:ℝ)⁻¹)) hf
      linarith only [a]

/-- All 46 masks cost at most 92q, with arbitrary physical signs and no
assumption on the auxiliary input mean. -/
theorem nonstar_norm (hp2 : p≠2) (four : Target.FourCycle) (sg : Mask→ℝ) (hsg : ∀ M,|sg M|≤1)
    (G : ZMod p→ZMod p→ℝ) (hd : ∀ s,G s s=0) :
    nrm (cube p (Fin 3)) (fun x => ∑ M∈nonstars,sg M*masked M G x) ≤
      (92*(p:ℝ)⁻¹)*nrm ((fieldLaw p).product (fieldLaw p)) (fun z => G z.1 z.2) := by
  let ν := cube p (Fin 3)
  let N := nrm ((fieldLaw p).product (fieldLaw p)) (fun z => G z.1 z.2)
  have hm (M : Mask) (hM : M∈nonstars) : nrm ν (masked M G) ≤ (2*(p:ℝ)⁻¹)*N := by
    apply nrm_le_of_sq_le _ _ (by positivity)
    dsimp only [N,ν]
    rw [nrm_sq_expect,nrm_sq_expect,FiniteLaw.expect_product]
    exact (mask_energy hp2 four hM G hd).trans_eq (by ring)
  have hmul (M : Mask) (hM : M∈nonstars) : nrm ν (fun x => sg M*masked M G x)≤ (2*(p:ℝ)⁻¹)*N := by
    exact ((nrm_mul_le ν (fun _ => sg M) (masked M G) zero_le_one (fun _ => hsg M)).trans_eq (one_mul _)).trans (hm M hM)
  apply (nrm_sum_le _ _ _).trans
  apply (sum_le_sum hmul).trans_eq
  rw [sum_const,nonstars_size,nsmul_eq_mul]; dsimp [N]; ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
