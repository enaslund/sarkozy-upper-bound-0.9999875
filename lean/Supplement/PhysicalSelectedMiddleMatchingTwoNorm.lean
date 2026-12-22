module

public import Supplement.PhysicalSelectedMiddleMatchingTwoSector

/-! A two-prime sector of the actual skew costs twice the product of the
centered coupling norm and its centered symmetric norm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.IndexSupport Sarkozy.Mixing Sarkozy.NormBoundsPaper2 Sarkozy.SignedGram
open scoped BigOperators

variable {K : Type} [Fintype K] [DecidableEq K] {X : K→Type} [∀k,Fintype (X k)] [∀k,DecidableEq (X k)]

private theorem mixed_two_dot {m : ∀k,X k→ℝ} (hm : ∀k x,0 ≤ m k x) (hm1 : ∀k,∑x,m k x=1)
    {P : ∀k,Matrix (X k) (X k) ℝ} (hP : IsCoupling m P) (hpos : ∀k x y,0 ≤ P k x y)
    {ρ σ : ℝ} (hr : 0 ≤ ρ) (hsig : 0 ≤ σ) (hrho : ∀k,CentredNorm (m k) (P k) ρ)
    (hsym : ∀k,CentredNorm (m k) (symM (P k)) σ) (l : K→Bool) (i j : K) (hij : i≠j)
    (hs : univ.filter (fun k=>l k=true)={i,j}) (u v : (∀k,X k)→ℝ) :
    |u ⬝ᵥ (piKron (averageAt P i)*ᵥ (SP m l*ᵥ v))|  ≤ 
      (ρ*σ)*Real.sqrt (ip m u u)*Real.sqrt (ip m (SP m l*ᵥ v) (SP m l*ᵥ v)) := by
  let d k := if k=i then σ else ρ
  have hdn k : CentredNorm (m k) (averageAt P i k) (d k) := by
    by_cases he : k=i
    · simpa only [averageAt,d,ite_eq_left he] using hsym k
    · simpa only [averageAt,d,ite_eq_right he] using hrho k
  have hpn k x y : 0 ≤ averageAt P i k x y := by
    by_cases he : k=i
    · simpa only [averageAt,ite_eq_left he] using symM_nonneg (hpos k) x y
    · simpa only [averageAt,ite_eq_right he] using hpos k x y
  have hp : (∏k∈univ.filter (fun k=>l k=true),d k)=ρ*σ := by
    rw [hs,prod_pair hij]
    simp only [d,ite_true,ite_eq_right hij.symm,mul_comm]
  have h := sector_dot_sq_le hm hm1 (avg_coupling hP i) hpn d hdn l u v
  rw [hp] at h
  exact abs_le_of_sq_le' (ip_nonneg hm u) (mul_nonneg hr hsig) h

theorem two_sector_skew {m : ∀k,X k→ℝ} (hm : ∀k x,0 ≤ m k x) (hm1 : ∀k,∑x,m k x=1)
    {P : ∀k,Matrix (X k) (X k) ℝ} (hP : IsCoupling m P) (hpos : ∀k x y,0 ≤ P k x y)
    {ρ σ : ℝ} (hr : 0 ≤ ρ) (hsig : 0 ≤ σ) (hrho : ∀k,CentredNorm (m k) (P k) ρ)
    (hsym : ∀k,CentredNorm (m k) (symM (P k)) σ) (l : K→Bool) (i j : K) (hij : i≠j)
    (hs : univ.filter (fun k=>l k=true)={i,j}) (u v : (∀k,X k)→ℝ) :
    let f := SP m l*ᵥ u
    let g := SP m l*ᵥ v
    |chg P P (1/2) (-1/2) 0 f g|  ≤  2*(ρ*σ)*Real.sqrt (ip m f f)*Real.sqrt (ip m g g) := by
  let f := SP m l*ᵥ u
  let g := SP m l*ᵥ v
  let T := fun k=>piKron (averageAt P k)
  let Z := ρ*σ*Real.sqrt (ip m f f)*Real.sqrt (ip m g g)
  have hsr : univ.filter (fun k=>l k=true)={j,i} := hs.trans (pair_comm i j)
  have eq := congrArg (fun M=>f ⬝ᵥ (M*ᵥ v)) (two_sector_matrix hP l i j hij hs)
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,dotProduct_add,dotProduct_sub,←Matrix.mulVec_mulVec] at eq
  change f ⬝ᵥ (piKron P*ᵥ g)-f ⬝ᵥ ((piKron P)ᵀ*ᵥ g) =
    (f ⬝ᵥ (T i*ᵥ g)-f ⬝ᵥ ((T i)ᵀ*ᵥ g))+(f ⬝ᵥ (T j*ᵥ g)-f ⬝ᵥ ((T j)ᵀ*ᵥ g)) at eq
  have adj (M : Matrix (∀k,X k) (∀k,X k) ℝ) : f ⬝ᵥ (Mᵀ*ᵥ g)=g ⬝ᵥ (M*ᵥ f) := by
    rw [Matrix.mulVec_transpose,dotProduct_comm f,←Matrix.dotProduct_mulVec]
  simp_rw [adj] at eq
  have b1 : |f ⬝ᵥ (T i*ᵥ g)| ≤ Z := mixed_two_dot hm hm1 hP hpos hr hsig hrho hsym l i j hij hs f v
  have b2 : |g ⬝ᵥ (T i*ᵥ f)| ≤ Z := (mixed_two_dot hm hm1 hP hpos hr hsig hrho hsym l i j hij hs g u).trans_eq (by change ρ*σ*Real.sqrt (ip m g g)*Real.sqrt (ip m f f)=Z;dsimp [Z];ring)
  have b3 : |f ⬝ᵥ (T j*ᵥ g)| ≤ Z := mixed_two_dot hm hm1 hP hpos hr hsig hrho hsym l j i hij.symm hsr f v
  have b4 : |g ⬝ᵥ (T j*ᵥ f)| ≤ Z := (mixed_two_dot hm hm1 hP hpos hr hsig hrho hsym l j i hij.symm hsr g u).trans_eq (by change ρ*σ*Real.sqrt (ip m g g)*Real.sqrt (ip m f f)=Z;dsimp [Z];ring)
  change |chg P P (1/2) (-1/2) 0 f g| ≤ _
  have target : 2*(ρ*σ)*Real.sqrt (ip m f f)*Real.sqrt (ip m g g)=2*Z := by dsimp [Z];ring
  rw [target,chg,abs_le]
  rw [abs_le] at b1 b2 b3 b4
  constructor <;> linarith only [eq,b1.1,b1.2,b2.1,b2.2,b3.1,b3.2,b4.1,b4.2]

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
