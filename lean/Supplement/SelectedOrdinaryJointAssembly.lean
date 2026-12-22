module

public import Supplement.SelectedOrdinaryJointRows

/-! The doubled skew-Paley row and the doubled arm form expand into the two matching forms and
twice the physical folded cross form. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]

def pair {Y Z : Type*} (u v : Y→Z) (x : Bool×Y) : Z := if x.1 then v x.2 else u x.2

private theorem bool_sum (f : Bool→ℝ) : ∑a,f a=f false+f true := by
  rw [show (univ:Finset Bool)={false,true} by decide]
  simp

theorem split_sites (f : K→ℝ) : ∑x,f x = (∑i,f (false,i)) + ∑i,f (true,i) := by
  rw [Fintype.sum_prod_type,bool_sum]

theorem split_arms (f : H→ℝ) : ∑x∈armSet,f x = (∑T∈J,f (false,T)) + ∑T∈J,f (true,T) := by
  rw [armSet,sum_product,bool_sum]

private theorem edge_cases (i j : I) : edgeR (false,i) (false,j)=dR false i j ∧
    edgeR (true,i) (true,j)=dR false i j ∧ edgeR (false,i) (true,j)=dR true i j ∧
    edgeR (true,i) (false,j)= -dR true j i := by
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [edgeR,edgeI,dR,coeff] <;> ring

private theorem arm_cases (h3 : p%4=3) (i : I) (T : Finset I) :
    armR (false,i) (false,T)=aR p false i T ∧ armR (true,i) (true,T)=aR p false i T ∧
    armR (false,i) (true,T)=aR p true i T ∧ armR (true,i) (false,T)=bR true i T := by
  simp only [armR,armI,basis,aR,bR,rowParityCoef,coefB,coeff,Int.cast_prod,Int.cast_mul,Int.cast_ofNat,
    PaleyGauss.chiR,chi_neg_one h3,Int.cast_neg,Int.cast_one]
  norm_num only [Bool.false_eq_true, Bool.true_eq_false,ite_false,ite_true,Bool.not_false,Bool.not_true,
    Int.cast_neg,Finset.prod_neg]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

private theorem ba (h3 : p%4=3) (i : I) (T : Finset I) : bR false i T = aR p false i T := by
  have skew : ∀ i j, matrix false i j = -matrix false j i := by decide +kernel
  have real (i j : I) : coeff false i j= -coeff false j i := by exact_mod_cast skew i j
  simp only [bR,aR,coefB_eq_coefA real,coefA,rowParityCoef,PaleyGauss.chiR,chi_neg_one h3,Int.cast_neg,Int.cast_one]

noncomputable abbrev μ (p : ℕ) [Fact p.Prime] := FiniteLaw.uniform (ZMod p)
noncomputable def edgeForm (x : K→ZMod p→ℝ) : ℝ := ∑i,∑j,edgeR i j*ip (μ p) (x i) (paley p (x j))
noncomputable def armForm (x : K→ZMod p→ℝ) (y : H→ZMod p→ℝ) : ℝ :=
  ∑i,∑s∈armSet,armR i s*ip (μ p) (x i) (y s)

noncomputable def form (d : Bool) (u : I→ZMod p→ℝ) (U : Finset I→ZMod p→ℝ)
    (v : I→ZMod p→ℝ) (V : Finset I→ZMod p→ℝ) : ℝ := mForm (dR d) J (aR p d) J (bR d) u U v V

theorem assembly (h3 : p%4=3) (u v : I→ZMod p→ℝ) (U V : Finset I→ZMod p→ℝ) :
    edgeForm (pair u v)+2*armForm (pair u v) (pair U V) =
      form false u U u U+form false v V v V+2*form true u U v V := by
  have back : ∑i,∑j,-dR true j i*ip (μ p) (v i) (paley p (u j))=
      ∑i,∑j,dR true i j*ip (μ p) (u i) (paley p (v j)) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by rw [ip_paley_anti h3 (v j) (u i)];ring
  unfold form mForm edgeForm armForm
  simp only [split_sites,split_arms,pair,ite_false,ite_true,Bool.false_eq_true,Finset.sum_add_distrib,
    fun i j=>(edge_cases i j).1,fun i j=>(edge_cases i j).2.1,fun i j=>(edge_cases i j).2.2.1,fun i j=>(edge_cases i j).2.2.2,
    fun i T=>(arm_cases h3 i T).1,fun i T=>(arm_cases h3 i T).2.1,fun i T=>(arm_cases h3 i T).2.2.1,fun i T=>(arm_cases h3 i T).2.2.2]
  simp only [μ] at back ⊢
  simp only [ba h3,ip_comm' _ (U _) (u _),ip_comm' _ (V _) (v _),ip_comm' _ (U _) (v _),back]
  ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
