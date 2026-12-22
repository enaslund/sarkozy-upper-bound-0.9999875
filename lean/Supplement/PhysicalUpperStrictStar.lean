module

public import Supplement.PhysicalUpperStrictProjection
public import Supplement.PhysicalUpperStrictTargets
public import Sarkozy.PartVLaws.RowRestriction
public import Sarkozy.JointRows.PaleyCx

/-! The twelve SS star terms on the unconditioned nine-label cube. The active
triples are disjoint in each of the four emitted records. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Star

open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.PartVLaws
  Sarkozy.PartVLaws.FieldGraphs Sarkozy.FiveType.Blocks Sarkozy.Cuts
open Sarkozy.Recentering (nrm)
variable {p : ℕ} [Fact p.Prime]

abbrev Idx := RowCase.FE1.Index
abbrev Triple (p : ℕ) := Idx → ZMod p
noncomputable def triple (p : ℕ) [Fact p.Prime] : FiniteLaw (Triple p) := blockLaw (fun _ : Idx => FiniteLaw.uniform (ZMod p))
noncomputable def cube (p : ℕ) [Fact p.Prime] : FiniteLaw (Fin 3 → Triple p) := blockLaw (fun _ : Fin 3 => triple p)

noncomputable def star (p : ℕ) [Fact p.Prime] : Triple p → Triple p → ℝ := starKernel (p:=p) (RowCase.FE1.coefficients (p:=p)) (sets2 Idx)

/-- The FE one-layer cross signs are positive exactly on the off-diagonal
six-cycle, the support and signs of the SS comparison. -/
theorem signs (i j : Idx) : RowCase.FE1.coefficients (p:=p) i j = if i.1=j.1 then 0 else 1 := by
  have geo : ∀ a b : Idx, RowCase.FE1.crossSign a b = if a.1=b.1 then 0 else 1 := by decide +kernel
  rw [RowCase.coefficients,geo]
  split <;> simp [PaleyGauss.chiR]

theorem centered (h3 : p%4=3) (f g : Triple p → ℝ) (hf : (triple p).expect f=0)
    (hg : (triple p).expect g=0) :
    |kernelForm (triple p) (triple p) (star p) f g| ≤
      ((1+√2)*(√(p:ℝ))⁻¹)*nrm (triple p) f*nrm (triple p) g := by
  let U := FiniteLaw.uniform (ZMod p)
  have h := RowCase.FE1.star_bound (by omega : p≠2) (fun _ => U) (κ:=1) (β:=0)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by simp [U,FiniteLaw.uniform,ZMod.card,one_div])
    (fun _ _ t _ => by simp [U,mchi,FiniteLaw.expect_uniform,PaleyGauss.sum_chiR_sub h3]) f g hf hg
  have hstar : Star.eStar 2 (√1) = 1+√2 := by
    unfold Star.eStar
    rw [Real.sqrt_one]
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hs : √((2:ℝ)^2+4*1^2)=2*√2 := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      nlinarith
    rw [hs]; ring
  simp only [RowCase.degree,RowCase.gram,Nat.cast_ofNat,Nat.cast_one,mul_zero,add_zero,one_mul,hstar] at h
  rw [←Restrict.kf_eq_kernelForm,triple,kf_eq_bform]
  unfold star Recentering.nrm Recentering.ip
  simpa only [U,FiveType.nrm,FiveType.ip,mul_comm (√(p:ℝ))⁻¹] using h

variable {T : Type} [Fintype T] [DecidableEq T]

private theorem one_row (μ : FiniteLaw T) (i : Fin 3) :
    (blockLaw (fun _ : Fin 3 => μ)).map (fun x => x i) = μ := by
  apply law_eq_of_expect
  intro f
  rw [FiniteLaw.expect_map]
  have h := expect_blockLaw_prod (fun _ : Fin 3 => μ) (fun j => if j=i then f else fun _ => 1)
  fin_cases i <;> simpa [Fin.prod_univ_three,Function.comp_def,FiniteLaw.expect_const] using h

omit [DecidableEq T] in
private theorem independent (μ : FiniteLaw T) (i j : Fin 3) (hne : i≠j) (u v : T → ℝ) :
    let ν := blockLaw (fun _ : Fin 3 => μ)
    ν.expect (fun x => u (x i)*v (x j))=μ.expect u*μ.expect v := by
  have h := expect_blockLaw_prod (fun _ : Fin 3 => μ) (fun k => if k=i then u else if k=j then v else fun _ => 1)
  fin_cases i <;> fin_cases j
  all_goals first | exact (hne rfl).elim | skip
  all_goals simp [Fin.prod_univ_three,FiniteLaw.expect_const] at h
  all_goals first | exact h | exact ((blockLaw (fun _ : Fin 3 => μ)).expect_congr (fun x => mul_comm _ _)).trans (h.trans (mul_comm _ _))

/-- Both orientations of the SS comparison are tested against the *same*
full functions. Independence of the two disjoint triples gives the factor 1/2. -/
theorem oriented (h3 : p%4=3) (i j : Fin 3) (hij : i≠j) (f g : (Fin 3 → Triple p) → ℝ)
    (hf : (cube p).expect f=0) (hg : (cube p).expect g=0) :
    let K := kernelForm (cube p) (cube p) (fun x y => star p (x i) (y j))
    let c := (1+√2)*(√(p:ℝ))⁻¹/2*nrm (cube p) f*nrm (cube p) g
    |(K f g+K g f)/2| ≤ c ∧ |(K f g-K g f)/2| ≤ c := by
  apply Projection.half (cube p) (fun x => x i) (fun x => x j) _ (star p) (by positivity) _ f g hf hg
  · intro u v
    have eu := FiniteLaw.expect_map (cube p) (fun x => x i) u
    have ev := FiniteLaw.expect_map (cube p) (fun x => x j) v
    rw [show cube p = blockLaw (fun _ : Fin 3 => triple p) from rfl,one_row] at eu ev
    exact (independent (triple p) i j hij u v).trans (congrArg₂ (·*·) eu ev)
  · rw [show cube p = blockLaw (fun _ : Fin 3 => triple p) from rfl,one_row,one_row]
    exact centered h3

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict.Star
