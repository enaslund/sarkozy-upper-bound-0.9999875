module

public import Supplement.SelectedUpperRowLayerJointArms

/-! Identify the actual centered Paley feature quadratic with ordinary
singleton and uncentered arm functions on the union of the pin cells. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Matrix Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
open Sarkozy.JointRows.PaleyGauss
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

noncomputable def sing (ν : I→FiniteLaw (ZMod p)) (f g : (I→ZMod p)→ℝ) (i : I⊕I) :=
  Sum.elim (featU ν densityCap f) (featU ν densityCap g) i
noncomputable def arm0 (ν : I→FiniteLaw (ZMod p)) (f g : (I→ZMod p)→ℝ) (c : Arms) :=
  Sum.elim (fun s : J=>featW ν densityCap f s) (fun s : J=>featW ν densityCap g s) c
noncomputable def observed (ν : I→FiniteLaw (ZMod p)) (f g : (I→ZMod p)→ℝ) (t : ZMod p) (i : Fin 12) : ℝ :=
  sing ν f g (index.symm i) t
open Classical in
noncomputable def armTest (ν : I→FiniteLaw (ZMod p)) (f g : (I→ZMod p)→ℝ) (t : ZMod p) (c : Arms) : ℝ :=
  if ∃i,(ν i).weight t≠0 then
    (Real.sqrt densityCap*(√(p:ℝ))⁻¹)⁻¹ * Sum.elim (fun s : J=>wStar ν s f t) (fun s : J=>wStar ν s g t) c
  else 0

theorem singleton_mean (ν : I→FiniteLaw (ZMod p)) {f g : (I→ZMod p)→ℝ}
    (hf : (blockLaw ν).expect f=0) (hg : (blockLaw ν).expect g=0) (i : I⊕I) :
    (FiniteLaw.uniform (ZMod p)).expect (sing ν f g i)=0 := by
  rcases i with i|i <;> first | exact expect_featU ν _ hf i | exact expect_featU ν _ hg i

theorem arm_mean (ν : I→FiniteLaw (ZMod p)) (f g : (I→ZMod p)→ℝ) (c : Arms) :
    (FiniteLaw.uniform (ZMod p)).expect (arm0 ν f g c)=0 := by
  rcases c with s|s <;> exact expect_featW ν _ _ _

theorem uncenter_arm (ν : I→FiniteLaw (ZMod p)) {f g : (I→ZMod p)→ℝ}
    (hf : (blockLaw ν).expect f=0) (hg : (blockLaw ν).expect g=0) (i : I⊕I) (c : Arms) :
    ip (FiniteLaw.uniform (ZMod p)) (sing ν f g i) (arm0 ν f g c) =
      (FiniteLaw.uniform (ZMod p)).expect (fun t=>sing ν f g i t*armTest ν f g t c) := by
  classical
  let μ := FiniteLaw.uniform (ZMod p)
  let u := sing ν f g i
  let h := Sum.elim (fun s : J=>wStar ν s f) (fun s : J=>wStar ν s g) c
  let scale := (Real.sqrt densityCap*(√(p:ℝ))⁻¹)⁻¹
  have eq (t : ZMod p) : arm0 ν f g c t=scale*(h t-μ.expect h) := by cases c <;> rfl
  have plain : μ.expect (fun t=>u t*(scale*(h t-μ.expect h)))=μ.expect (fun t=>u t*(scale*h t)) := by
    have id : (fun t=>u t*(scale*(h t-μ.expect h)))=fun t=>u t*(scale*h t)-u t*(scale*μ.expect h) := by funext;ring
    rw [id,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,show μ.expect u=0 from singleton_mean ν hf hg i,zero_mul,sub_zero]
  unfold ip
  simp_rw [eq]
  apply plain.trans
  apply μ.expect_congr
  intro t
  by_cases hx : ∃j,(ν j).weight t≠0
  · rcases c with q|q <;> simp [armTest,h,scale,hx,u]
  · have no (j : I) : (ν j).weight t=0 := by by_contra h;exact hx ⟨j,h⟩
    have zero : u t=0 := by cases i <;> exact ustar_zero ν densityCap _ _ _ (no _)
    change u t*(scale*h t)=u t*_
    rw [zero,zero_mul,zero_mul]

theorem actual_form (h3 : p%4=3) (ν : I→FiniteLaw (ZMod p)) {f g : (I→ZMod p)→ℝ}
    (hf : (blockLaw ν).expect f=0) (hg : (blockLaw ν).expect g=0) :
    let μ := FiniteLaw.uniform (ZMod p)
    let u := observed ν f g
    let v := armTest ν f g
    Sector.qMat (jointZ DE D) (jointA DE D J) (paleyJ h3) (jointFeat ν densityCap J f g) =
      Eig.zqForm μ (paley p) skewMatrix u+
      2*μ.expect (fun t=>∑c : Arms,(∑i,A i c*u t i)*v t c) := by
  intro μ u v
  let V := jointFeat ν densityCap J f g
  have left (i : I⊕I) : V.ofLp (.inl i)=embC (sing ν f g i) := by cases i <;> rfl
  have right (c : Arms) : V.ofLp (.inr c)=embC (arm0 ν f g c) := by cases c <;> rfl
  have s1 (i j : I⊕I) : inner ℝ (V.ofLp (.inl i)) (paleyJ h3 (V.ofLp (.inl j)))=
      ip μ (sing ν f g i) (paley p (sing ν f g j)) := by
    rw [left,left];exact inner_embC_paley h3 (singleton_mean ν hf hg i) (singleton_mean ν hf hg j)
  have s2 (i : I⊕I) (c : Arms) : inner ℝ (V.ofLp (.inl i)) (V.ofLp (.inr c))=
      μ.expect (fun t=>sing ν f g i t*v t c) := by
    rw [left,right,inner_embC (singleton_mean ν hf hg i) (arm_mean ν f g c)]
    exact uncenter_arm ν hf hg i c
  unfold Sector.qMat
  change (∑i,∑j,jointZ DE D i j*inner ℝ (V.ofLp (.inl i)) (paleyJ h3 (V.ofLp (.inl j))))+
    2*(∑i,∑c,jointA DE D J i c*inner ℝ (V.ofLp (.inl i)) (V.ofLp (.inr c))) = _
  simp_rw [s1,s2]
  congr 1
  · unfold Eig.zqForm
    rw [← index.sum_comp]
    apply sum_congr rfl
    intro i _
    rw [← index.sum_comp]
    apply sum_congr rfl
    intro j _
    rw [←z_real]
    simp only [u,observed,Equiv.symm_apply_apply,ip,skewMatrix,of_apply]
  · congr 1
    simp_rw [sum_mul,expect_finset_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    rw [← index.sum_comp]
    apply sum_congr rfl
    intro i _
    rw [←FiniteLaw.expect_const_mul]
    apply μ.expect_congr
    intro t
    simp only [A,u,observed,Equiv.symm_apply_apply]
    ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
