module

public import Sarkozy.SpectralD.StarMatrixNorm

/-! Visible and hidden coordinate blocks in the class-three Fourier form of a star matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.ObservedBlocks

open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open scoped ComplexConjugate BigOperators

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] (V : I → Prop) [DecidablePred V]

def principal (M : I → I → ℝ) (i j : I) := if V i ∧ V j then M i j else 0

noncomputable def keep (u : I → ZMod p → ℂ) (i : I) := if V i then u i else 0
noncomputable def drop (u : I → ZMod p → ℂ) (i : I) := if V i then 0 else u i

theorem split_form (M N : I → I → ℝ) (u : I → ZMod p → ℂ) :
    blockForm M N u u = blockForm (principal V M) (principal V N) u u +
      blockForm M N (drop V u) u + blockForm M N (keep V u) (drop V u) := by
  have zphi : phiHat (0 : ZMod p → ℂ) = 0 := by funext t; simp [phiHat,gaussOp]
  have zl (x : ZMod p → ℂ) : ip 0 x = 0 := by simp [ip]
  have zr (x : ZMod p → ℂ) : ip x 0 = 0 := by simp [ip]
  simp only [blockForm_expand,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : V i <;> by_cases hj : V j <;> simp [principal,drop,keep,hi,hj,zphi,zl,zr]

theorem block_bound (hp2 : p≠2) (hp3 : p%4=3) (M N : I → I → ℝ)
    {k K : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hvv : NormLe (matI (principal V M) (principal V N)) k)
    (hfull : NormLe (matI M N) K) (u : I → ZMod p → ℂ) (hu : ∀ i,meanC (u i) = 0) :
    ‖blockForm M N u u‖ ≤ k * (∑ i,l2sq (u i)) +
      2*K*Real.sqrt (∑ i,l2sq (u i))*Real.sqrt (∑ i,l2sq ((drop V u) i)) := by
  let A := ∑ i,l2sq (u i)
  let H := ∑ i,l2sq (drop V u i)
  have ha : 0 ≤ A := sum_nonneg fun i _ => l2sq_nonneg (u i)
  have hh : 0 ≤ H := sum_nonneg fun i _ => l2sq_nonneg (drop V u i)
  have vz : meanC (0 : ZMod p → ℂ) = 0 := by simp [meanC]
  have hL (i : I) : meanC (keep V u i)=0 := by unfold keep; split <;> first | exact hu i | exact vz
  have hH (i : I) : meanC (drop V u i)=0 := by unfold drop; split <;> first | exact hu i | exact vz
  have hsum : ∑ i,l2sq (keep V u i) ≤ A := by
    apply sum_le_sum
    intro i _
    unfold keep
    split
    · exact le_refl _
    · simpa [l2sq] using (l2sq_nonneg (u i))
  have h1 := norm_blockForm_le hp2 hp3 _ _ hk hvv u u hu
  have h2 := norm_blockForm_le hp2 hp3 _ _ hK hfull (drop V u) u hH
  have h3 := norm_blockForm_le hp2 hp3 _ _ hK hfull (keep V u) (drop V u) hL
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hK)
    (Real.sqrt_nonneg H)
  rw [split_form V]
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans
  have step := add_le_add (add_le_add h1 h2) (h3.trans h4)
  apply step.trans_eq
  change k*√A*√A + K*√H*√A + K*√A*√H = k*A + 2*K*√A*√H
  rw [mul_assoc k,Real.mul_self_sqrt ha]
  ring

theorem principal_norm_of_chart {J : Type*} [Fintype J] [DecidableEq I]
    (e : J → I) (hinj : Function.Injective e) (image_eq : univ.image e = univ.filter V)
    (M N : I → I → ℝ) (K : J → J → ℂ) {k : ℝ} (hk : 0 ≤ k)
    (hmat : ∀ i j, matI M N (e i) (e j) = K i j) (hK : NormLe K k) :
    NormLe (matI (principal V M) (principal V N)) k := by
  intro y x
  have reindex (f : I → ℂ) : ∑ i, (if V i then f i else 0) = ∑ j, f (e j) := by
    rw [←sum_filter,←image_eq,sum_image (fun _ _ _ _ h => hinj h)]
  have ht (i j : I) : conj (y i)*matI (principal V M) (principal V N) i j*x j =
      if V i then (if V j then conj (y i)*matI M N i j*x j else 0) else 0 := by
    by_cases hi : V i <;> by_cases hj : V j <;> simp [principal,matI,hi,hj]
  have hf : bform (matI (principal V M) (principal V N)) y x = bform K (y ∘ e) (x ∘ e) := by
    unfold bform
    simp_rw [ht]
    have row (i : I) : ∑ j, (if V i then (if V j then conj (y i)*matI M N i j*x j else 0) else 0) =
        if V i then ∑ j, conj (y i)*matI M N i (e j)*x (e j) else 0 := by
      by_cases h : V i
      · simp only [ite_eq_left h]
        exact reindex _
      · simp [h]
    simp_rw [row]
    rw [reindex]
    simp only [hmat,Function.comp_apply]
  have hn (w : I → ℂ) : vnorm (w ∘ e) ≤ vnorm w := by
    apply Real.sqrt_le_sqrt
    change ∑ i, ‖w (e i)‖^2 ≤ ∑ i, ‖w i‖^2
    rw [←sum_image (s:=univ) (f:=fun i => ‖w i‖^2) (fun _ _ _ _ h => hinj h)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  rw [hf]
  apply (hK _ _).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hn y) hk) (hn x) (vnorm_nonneg _) (mul_nonneg hk (vnorm_nonneg _))

end Sarkozy.RecordInduction.UpperPrime.ObservedBlocks
