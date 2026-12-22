module

public import Supplement.PhysicalSelectedMiddleMatchingPrimeRates

/-! The exact two-prime cancellation for the skew of a tensor product of
couplings on a two-coordinate Hoeffding sector. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.IndexSupport Sarkozy.Mixing Sarkozy.NormBoundsPaper2 Sarkozy.SignedGram
open scoped BigOperators

variable {K : Type} [Fintype K] [DecidableEq K] {X : K→Type} [∀k,Fintype (X k)] [∀k,DecidableEq (X k)]

noncomputable def averageAt (P : ∀k,Matrix (X k) (X k) ℝ) (i : K) (k : K) : Matrix (X k) (X k) ℝ :=
  if k=i then symM (P k) else P k

omit [Fintype K] [∀k,DecidableEq (X k)] in
theorem avg_coupling {m : ∀k,X k→ℝ} {P : ∀k,Matrix (X k) (X k) ℝ} (h : IsCoupling m P) (i : K) :
    IsCoupling m (averageAt P i) := by
  constructor
  · intro k x
    by_cases hi : k=i
    · simpa only [averageAt,ite_eq_left hi] using symM_row (h.row k) (h.col k) x
    · simpa only [averageAt,ite_eq_right hi] using h.row k x
  · intro k x
    by_cases hi : k=i
    · have hs : ∀y,symM (P k) y x=symM (P k) x y := fun y=>by rw [symM_entry,symM_entry,add_comm]
      simpa only [averageAt,ite_eq_left hi,hs] using symM_row (h.row k) (h.col k) x
    · simpa only [averageAt,ite_eq_right hi] using h.col k x

omit [Fintype K] [DecidableEq K] [∀k,DecidableEq (X k)] in
private theorem cov_transpose {m : ∀k,X k→ℝ} {P : ∀k,Matrix (X k) (X k) ℝ} (h : IsCoupling m P) :
    IsCoupling m (fun k=>(P k)ᵀ) := ⟨h.col,h.row⟩

private theorem inactive {Y : Type} [Fintype Y] [DecidableEq Y] (m : Y→ℝ) (P : Matrix Y Y ℝ)
    (h : ∀a,∑y,P a y=m a) (a b : Y) : (P*wProj m false false) a b=m a*m b := by
  simp only [wProj, Bool.false_eq_true,ite_false,Matrix.mul_apply,avgMatrix,←sum_mul,h]

private theorem extract_two (F : K→ℝ) (i j : K) (hij : i≠j) :
    (∏k,F k)=F i*F j*∏k∈(univ.erase i).erase j,F k := by
  have hj : j∈univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  rw [←mul_prod_erase univ F (mem_univ i),←mul_prod_erase (univ.erase i) F hj,mul_assoc]

/-- Outside the two active coordinates every projected coupling is the same
rank-one matrix. The two remaining factors satisfy `PQ − PᵀQᵀ =
(P−Pᵀ) sym(Q) + sym(P) (Q−Qᵀ)`. -/
theorem two_sector_matrix {m : ∀k,X k→ℝ} {P : ∀k,Matrix (X k) (X k) ℝ} (h : IsCoupling m P)
    (l : K→Bool) (i j : K) (hij : i≠j) (hs : univ.filter (fun k=>l k=true)={i,j}) :
    piKron P*SP m l-(piKron P)ᵀ*SP m l=
      (piKron (averageAt P i)*SP m l-(piKron (averageAt P i))ᵀ*SP m l)+
      (piKron (averageAt P j)*SP m l-(piKron (averageAt P j))ᵀ*SP m l) := by
  ext x y
  let q (k : K) := wProj (m k) false (l k)
  let f (P : ∀k,Matrix (X k) (X k) ℝ) k := (P k*q k) (x k) (y k)
  let r := ∏k∈(univ.erase i).erase j,m k (x k)*m k (y k)
  have fact (T : ∀k,Matrix (X k) (X k) ℝ) (ht : IsCoupling m T) :
      (piKron T*SP m l) x y=f T i*f T j*r := by
    simp only [SP,piKron_mul,piKron_apply]
    change (∏k,f T k)=_
    rw [extract_two _ i j hij]
    apply congrArg (fun z : ℝ=>f T i*f T j*z)
    apply prod_congr rfl
    intro k hk
    have hkj := (mem_erase.mp hk).1
    have hki := (mem_erase.mp (mem_erase.mp hk).2).1
    have hl : l k=false := by
      cases he : l k
      · rfl
      · have hh : k∈univ.filter (fun k=>l k=true) := mem_filter.mpr ⟨mem_univ k,he⟩
        rw [hs] at hh
        simp only [mem_insert,mem_singleton] at hh
        exact False.elim (hh.elim hki hkj)
    simp only [f,q,hl,inactive _ _ (ht.row k)]
  have fa k : f (fun h=>symM (P h)) k=(f P k+f (fun h=>(P h)ᵀ) k)/2 := by
    simp only [f,symM,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  have hsM (T : ∀k,Matrix (X k) (X k) ℝ) (k : K) : (fun h=>(averageAt T k h)ᵀ)=averageAt (fun h=>(T h)ᵀ) k := by
    funext h
    by_cases e : h=k
    · simp only [averageAt,ite_eq_left e]
      rw [symM_transpose]
      simp only [symM,Matrix.transpose_transpose,add_comm]
    · simp only [averageAt,ite_eq_right e]
  have fself (T : ∀k,Matrix (X k) (X k) ℝ) (k : K) : f (averageAt T k) k=f (fun h=>symM (T h)) k := by simp only [f,averageAt,ite_true]
  have fother (T : ∀k,Matrix (X k) (X k) ℝ) (k z : K) (hz : z≠k) : f (averageAt T k) z=f T z := by simp only [f,averageAt,ite_eq_right hz]
  have ft k : f (fun h=>symM ((P h)ᵀ)) k=f (fun h=>symM (P h)) k := by
    simp only [f,symM,Matrix.transpose_transpose,add_comm]
  simp only [Matrix.sub_apply,Matrix.add_apply,piKron_transpose]
  rw [fact _ h,fact _ (cov_transpose h),fact _ (avg_coupling h i),fact _ (cov_transpose (avg_coupling h i)),
    fact _ (avg_coupling h j),fact _ (cov_transpose (avg_coupling h j))]
  simp only [hsM,fself,fother _ i j hij.symm,fother _ j i hij,ft,fa]
  ring

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
