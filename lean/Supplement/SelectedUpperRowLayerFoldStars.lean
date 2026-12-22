module

public import Supplement.SelectedUpperRowLayerCyclePhysical

/-! The eighteen folded edges on six physical layer-field sites and the
two arm Gram prices. At a fixed field element at most one coordinate
in each rotation orbit carries a singleton. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV
open Sarkozy.JointRows Sarkozy.JointRows.PaleyGauss Sarkozy.JointRows.StarOps Sarkozy.Labellings
open LayerCycles (orbit)
open ReservedFold (unitLaw)
abbrev I := Fin 2×Fin 3
def coeff (i j : I) : ℤ := if twoLayerEdge typeF typeL (0,orbit i,(0:Fin 1)) (2,orbit j,0) then 1 else 0
abbrev D (i j : I) : ℝ := (coeff i j:ℝ)
abbrev J := sets2 I

theorem physical_edges : (∀ i j : I,
    ((0,orbit i,(0:Fin 1)),(2,orbit j,0))∈(fieldGraph .F .L (Fin 1)).E ↔ coeff i j=1) ∧
    (∀ i j : I,((2,orbit j,(0:Fin 1)),(0,orbit i,0))∉(fieldGraph .F .L (Fin 1)).E) ∧ ((univ : Finset (I×I)).filter (fun e=>coeff e.1 e.2≠0)).card=18 := by
  simp only [fieldGraph,mem_twoLayerGraph]
  decide +kernel

private theorem checked : (∀ i : I, ∑k,(coeff k i)^2=3) ∧
    (∀ a b : Fin 3,0≤∑k,coeff k (0,a)*coeff k (1,b)) ∧
    (∀ a b : Fin 3,(∑k,coeff k (0,a)*coeff k (1,b))≤2) ∧
    (∀i:I,∑k,∑T∈J,(∏j∈T,coeff i j)*(∏j∈T,coeff k j)=6) ∧
    (∀i:I,∑k,∑T∈J,(∏j∈T,coeff j i)*(∏j∈T,coeff j k)=6) := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

theorem arm_grams (h3 : p%4=3) : (∀ i:I,∑k,∑T∈J,|rowParityCoef (p:=p) D i T| * |rowParityCoef (p:=p) D k T|=6) ∧
    (∀i:I,∑k,∑T∈J,|coefB D i T| * |coefB D k T|=6) := by
  have pos (i j : I) : 0≤D i j := by unfold D coeff; split <;> norm_num
  constructor <;> intro i
  · simp only [rowParityCoef,abs_mul,abs_pow,PaleyGauss.chiR,chi_neg_one h3,Int.cast_neg,
      Int.cast_one,abs_neg,abs_one,one_pow,one_mul,abs_prod,abs_of_nonneg (pos _ _)]
    dsimp only [D];exact_mod_cast checked.2.2.2.1 i
  · simp only [coefB,abs_prod,abs_of_nonneg (pos _ _)];dsimp only [D];exact_mod_cast checked.2.2.2.2 i

private theorem sparse_square (u : I→ℝ)
    (H : ∀(i : Fin 2) (j k : Fin 3),j≠k → u (i,j)*u (i,k)=0) :
    (∑i,(∑j,D i j*u j)^2)≤5*∑j,u j^2 := by
  classical
  have choose (i : Fin 2) : ∃a : Fin 3,∀j,j≠a → u (i,j)=0 := by
    by_cases h : ∃k,u (i,k)≠0
    · obtain ⟨a,e⟩ := h;exact ⟨a,fun j n=>(mul_eq_zero.mp (H i j a n)).resolve_right e⟩
    · push Not at h;exact ⟨0,fun j _=>h j⟩
  obtain ⟨a,ha⟩ := choose 0
  obtain ⟨b,hb⟩ := choose 1
  let z := u (0,a)
  let w := u (1,b)
  have rep (j : I) : u j=(if j=(0,a) then z else 0)+(if j=(1,b) then w else 0) := by
    rcases j with ⟨s,l⟩;fin_cases s
    · by_cases e : l=a <;> simp [e,z,ha]
    · by_cases e : l=b <;> simp [e,w,hb]
  have xy (i : I) : (∑j,D i j*u j)=D i (0,a)*z+D i (1,b)*w := by
    simp_rw [rep, mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  have norm : ∑j,u j^2=z^2+w^2 := by
    have e (i : I) : u i^2=(if i=(0,a) then z^2 else 0)+(if i=(1,b) then w^2 else 0) := by
      rw [rep]; split_ifs <;> simp_all
    simp_rw [e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  have sq (j : I) : (∑i,D i j^2)=3 := by dsimp only [D];exact_mod_cast checked.1 j
  have nn : 0≤∑i,D i (0,a)*D i (1,b) := by dsimp only [D];exact_mod_cast checked.2.1 a b
  have ub : (∑i,D i (0,a)*D i (1,b))≤2 := by dsimp only [D];exact_mod_cast checked.2.2.1 a b
  have exp (i : I) : (D i (0,a)*z+D i (1,b)*w)^2 =
      D i (0,a)^2*z^2+D i (1,b)^2*w^2+(D i (0,a)*D i (1,b))*(2*z*w) := by ring
  simp_rw [xy,exp,sum_add_distrib,←sum_mul,sq,norm]
  nlinarith only [mul_nonneg nn (sq_nonneg (z-w)),mul_le_mul_of_nonneg_right ub (add_nonneg (sq_nonneg z) (sq_nonneg w))]

private theorem linear_row (i : I) (u : ZMod p→ℝ) (v : I→ZMod p→ℝ) :
    (∑j,D i j*ip (unitLaw p) u (paley p (v j)))=ip (unitLaw p) u (paley p (fun t=>∑j,D i j*v j t)) := by
  simp only [ip,←FiniteLaw.expect_const_mul,←expect_finset_sum]
  apply FiniteLaw.expect_congr;intro t;unfold paley;simp_rw [mul_sum];rw [sum_comm]
  apply sum_congr rfl;intro a _;apply sum_congr rfl;intro j _;ring

theorem singleton (h3 : p%4=3) (u v : I→ZMod p→ℝ) (H : ∀ (i : Fin 2) (j k : Fin 3),j≠k → ∀a,v (i,j) a*v (i,k) a=0) :
    |∑i,∑j,D i j*ip (unitLaw p) (u i) (paley p (v j))|≤√5*vectorNrm univ u*vectorNrm univ v := by
  simp_rw [linear_row]
  let w (i : I) := fun t=>∑j,D i j*v j t
  have hh (i) : |ip (unitLaw p) (u i) (paley p (w i))|≤nrm (unitLaw p) (u i)*nrm (unitLaw p) (w i) :=
    (abs_ip_le _ _ _).trans (mul_le_mul_of_nonneg_left (nrm_paley_le_odd (by omega : p≠2) _) (FiveType.nrm_nonneg _ _))
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i _=>hh i)).trans
  apply (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i=>nrm (unitLaw p) (u i)) (fun i=>nrm (unitLaw p) (w i))).trans
  have bound : (∑i,nrm (unitLaw p) (w i)^2)≤5*∑i,nrm (unitLaw p) (v i)^2 := by
    simp only [nrm_sq_eq_ip,ip,←expect_finset_sum,←FiniteLaw.expect_const_mul,←sq]
    exact (unitLaw p).expect_mono (fun t=>sparse_square (fun i=>v i t) (fun i j k e=>H i j k e t))
  have h := Real.sqrt_le_sqrt bound
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤5)] at h
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (by dsimp only [vectorNrm,Influence.vnorm];ring)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
