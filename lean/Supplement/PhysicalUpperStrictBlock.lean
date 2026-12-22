module

public import Supplement.PhysicalUpperStrictMatrices

/-! Tensor the SS comparison over the actual primes, using the same old
coupling and corrected coupling at each prime on every tensor sector. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Finset Matrix Sarkozy.Cuts Sarkozy.Recentering Sarkozy.IndexSupport Sarkozy.SignedGram
open Sarkozy.NormBoundsPaper2 (chg chg1 change_le)
open scoped BigOperators
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
    [∀ i,Nonempty (Half (ZMod (pr i)))] [∀ i,Nonempty (Full (ZMod (pr i)))]

noncomputable def blockHalfWeight (i : ι) := (FiniteLaw.uniform (Half (ZMod (pr i)))).weight
noncomputable def newMatrices (φ : Pattern) (hp : ∀ i, 2^47≤pr i) (h3 : ∀ i, pr i%4=3) (i : ι) :=
  matrixOf (repaired φ (hp i) (h3 i))
noncomputable def oldMatrices (i : ι) := matrixOf (oldPair (pr i))

/-- The full symmetric and skew costs on a block of primes, retaining
the rounded per-record coefficient from the paper. Here r bounds all local
reciprocal square roots. The published block has r=1/√(least prime). -/
theorem block_comparison (φ : Pattern) (hp : ∀ i, 2^47≤pr i) (h3 : ∀ i, pr i%4=3)
    (r : ℝ) (hr : ∀ i,(√(pr i:ℝ))⁻¹ ≤ r) (hr₀ : 0≤r) (hsmall : r≤1/100)
    (sym : Bool) (f g : (∀ i, Half (ZMod (pr i))) → ℝ) :
    let P := newMatrices pr φ hp h3
    let C := oldMatrices pr
    let m := blockHalfWeight pr
    let n := √(NormBoundsPaper2.ip m f f)*√(NormBoundsPaper2.ip m g g)
    |chg P C (1/2) (if sym then 1/2 else -(1/2)) (if sym then 1 else 0) f g| ≤ 1.208*r*n := by
  intro P C m n
  let a : ℝ := if sym then 1/2 else -(1/2)
  let b : ℝ := if sym then 1 else 0
  have hn : 1/2+a=b := by cases sym <;> norm_num [a,b]
  have hP : IsCoupling m P := ⟨fun i x => (new_coupling φ (hp i) (h3 i) x).1,
    fun i x => (new_coupling φ (hp i) (h3 i) x).2⟩
  have hC : IsCoupling m C := ⟨fun i x => (old_coupling x).1,fun i x => (old_coupling x).2⟩
  have hm : (abs (1/2:ℝ)+abs a)*(3*r)^2+abs b*r^2 ≤ 1.208*r := by
    cases sym <;> norm_num [a,b] <;> nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hsmall)]
  have ns (i) := matrix_norms φ (hp i) (h3 i) r (hr i)
  have step (i) (u v : Half (ZMod (pr i)) → ℝ) (hu : ∑ x,m i x*u x=0) (hv : ∑ x,m i x*v x=0) :
      |chg1 (P i) (C i) (1/2) a b u v|≤1.208*r*√(∑ x,m i x*u x^2)*√(∑ x,m i x*v x^2) := by
    let μ := FiniteLaw.uniform (Half (ZMod (pr i)))
    change _≤1.208*r*√(∑ x,μ.weight x*u x^2)*√(∑ x,μ.weight x*v x^2)
    rw [nrm_sum μ u,nrm_sum μ v]
    obtain ⟨s,k⟩ := prime_comparison φ (hp i) (h3 i) u v hu hv
    have hcost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr i) (by norm_num : 0≤(1.208:ℝ)))
      (mul_nonneg (nrm_nonneg μ u) (nrm_nonneg μ v))
    dsimp only [P,C,newMatrices,oldMatrices,chg1]
    rw [matrix_form (repaired φ (hp i) (h3 i)) u v, matrix_form (repaired φ (hp i) (h3 i)) v u,old_matrix (p:=pr i) u v]
    dsimp only at s k
    rw [old_symm v u] at s k
    rw [mul_assoc (1.208*r)]
    cases sym
    · apply le_trans _ (k.trans hcost)
      apply le_of_eq
      congr 1
      norm_num [a,b]
      ring
    · apply le_trans _ (s.trans hcost)
      apply le_of_eq
      congr 1
      norm_num [a,b]
      ring
  have h := change_le (m:=m) (fun i => (FiniteLaw.uniform _).nonneg)
    (fun i => (FiniteLaw.uniform _).total) hP hC (fun i x y => (repaired φ (hp i) (h3 i)).nonneg (x,y))
    (fun i x y => (oldPair (pr i)).nonneg (x,y)) hn (by positivity : 0≤3*r) (by linarith : 3*r≤1)
    hr₀ (by linarith : r≤1) (fun i => (ns i).1) (fun i => (ns i).2) (by positivity) hm step
    (fun _ => Classical.choice inferInstance) f g
  exact h.trans_eq (by dsimp only [n];ring)

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
