module

public import Supplement.SelectedUpperRowLayerJointArms

/-! The numerical pin gates and signed phase leave a single weighted
feature-energy inequality at the nominal price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Matrix Sarkozy.FiveType Sarkozy.JointRows Sarkozy.JointRows.StarOps
open scoped BigOperators

noncomputable abbrev K : ℝ := (k:ℝ)
noncomputable abbrev C : ℝ := (kap:ℝ)

theorem active_inj (a b : Fin 3) : Function.Injective (active a b) :=
  (by decide +kernel : ∀(a b : Fin 3) (i j : Fin 4), active a b i=active a b j→i=j) a b

def supports (a b : Fin 3) : Finset (Fin 12) := univ.map ⟨active a b,active_inj a b⟩

theorem restricted_sum (a b : Fin 3) (f : Fin 12→ℝ) (h : ∀i,i∉supports a b → f i=0) :
    ∑i,f i = ∑j,f (active a b j) := by
  rw [←Finset.sum_subset (subset_univ (supports a b)) (fun i _ hi=>h i hi),supports,sum_map]
  rfl

theorem pin_pointwise (validated : ∀ a b x,0≤Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD.form (gate a b) x) (a b : Fin 3) (y : Fin 12→ℝ) (hy : ∀i,i∉supports a b → y i=0) :
    K*C*(y ⬝ᵥ (potential *ᵥ y))+C^2*(y ⬝ᵥ (G *ᵥ y))≤K^2*(y ⬝ᵥ y) := by
  let e := active a b
  have q (M : Matrix (Fin 12) (Fin 12) ℝ) :
      y ⬝ᵥ (M *ᵥ y)=∑i : Fin 4,∑j : Fin 4,M (e i) (e j)*y (e i)*y (e j) := by
    unfold dotProduct mulVec
    rw [restricted_sum a b _ (fun i hi=>by rw [hy i hi,zero_mul])]
    apply sum_congr rfl
    intro i _
    change y (e i)*(∑j,M (e i) j*y j)=_
    rw [mul_sum,restricted_sum a b _ (fun j hj=>by rw [hy j hj,mul_zero,mul_zero])]
    exact sum_congr rfl fun j _=>by ring
  have norm : y ⬝ᵥ y=∑i : Fin 4,y (e i)^2 := by
    unfold dotProduct
    rw [restricted_sum a b _ (fun i hi=>by rw [hy i hi,mul_zero])]
    exact sum_congr rfl fun i _=>by ring
  have data := validated a b (fun i=>y (e i))
  have entry (i j : Fin 4) : ((Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD.entry (gate a b) i j:ℚ):ℝ) =
      (if i=j then K^2 else 0)-K*C*potential (e i) (e j)-C^2*G (e i) (e j) := by
    by_cases n : i=j <;> simp [Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD.entry,gate,e,t,K,C,potential,G,n]
  unfold Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD.form at data
  simp_rw [entry] at data
  rw [q,q,norm]
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at data
  have comb (M : Matrix (Fin 12) (Fin 12) ℝ) (c : ℝ) :
    ∑i : Fin 4,∑j : Fin 4,c*M (e i) (e j)*y (e i)*y (e j) =
      c*(∑i : Fin 4,∑j : Fin 4,M (e i) (e j)*y (e i)*y (e j)) := by
    simp only [mul_sum];exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  have diag : ∑i : Fin 4,K^2*y (e i)*y (e i)=K^2*(∑i : Fin 4,y (e i)^2) := by
    rw [mul_sum];exact sum_congr rfl fun i _=>by ring
  rw [comb,comb,diag] at data
  linarith only [data]

noncomputable def armPair (y : Fin 12→ℝ) (v : Arms→ℝ) : ℝ :=
  ∑c, (∑i,A i c*y i)*v c
noncomputable def armEnergy (v : Arms→ℝ) : ℝ := ∑c, (v c/weight c)^2

theorem lower_pointwise (validated : ∀ a b x,0≤Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD.form (gate a b) x) (a b : Fin 3) (y : Fin 12→ℝ) (hy : ∀i,i∉supports a b → y i=0) (v : Arms→ℝ) :
    -K*(y ⬝ᵥ y+armEnergy v) ≤ -C*(y ⬝ᵥ (potential *ᵥ y))+2*C*armPair y v := by
  have sums (c : Arms) : -(C^2/K)*(weight c^2*(∑i,A i c*y i)^2) - K*(v c/weight c)^2 ≤
      2*C*((∑i,A i c*y i)*v c) := by
    let s := ∑i,A i c*y i
    have h := sq_nonneg (C*weight c*s+K*(v c/weight c))
    have hpos : 0<K := by norm_num [K,k]
    have we := (weight_pos c).ne'
    change -(C^2/K)*(weight c^2*s^2)-K*(v c/weight c)^2≤2*C*(s*v c)
    apply (le_of_mul_le_mul_left (a:=K) _ hpos)
    have s1 : K*(-(C^2/K)*(weight c^2*s^2)-K*(v c/weight c)^2)=
        -(C*weight c*s)^2-(K*(v c/weight c))^2 := by field_simp [hpos.ne',we]
    have s2 : K*(2*C*(s*v c))=2*(C*weight c*s)*(K*(v c/weight c)) := by field_simp [we]
    rw [s1,s2]
    nlinarith only [h]
  have e := sum_le_sum (s:=univ) (fun c _=>sums c)
  simp only [sum_sub_distrib,←mul_sum,←gram_quadratic] at e
  have point := pin_pointwise validated a b y hy
  have hpos : 0<K := by norm_num [K,k]
  have t : C*(y ⬝ᵥ (potential *ᵥ y))+(C^2/K)*(y ⬝ᵥ (G *ᵥ y))≤K*(y ⬝ᵥ y) := by
    apply (le_of_mul_le_mul_left (a:=K) _ hpos)
    field_simp [hpos.ne']
    linarith only [point]
  unfold armEnergy armPair
  linarith only [t,e]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
