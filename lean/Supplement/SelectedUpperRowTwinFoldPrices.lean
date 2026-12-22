module

public import Supplement.SelectedUpperRowTwinMarginal
public import Sarkozy.JointRows.StarScalarBound

/-! The two middle-object twins have zero fixed pins. Their singleton
and every support containing one receive the smaller density price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.FiveType
  Sarkozy.Labellings Sarkozy.ExtractionK
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

abbrev J := sets2 (Fin 6)
abbrev D (i j : Fin 6) : ℝ := (sign i j:ℝ)
def weight (i : Fin 6) : ℤ := if group i=1 then 1 else 2
def arm (T : Finset (Fin 6)) : ℤ := if ∃ i∈T,group i=1 then 1 else 2
noncomputable abbrev c : ℝ := 1001/1000
noncomputable abbrev ws (i : Fin 6) : ℝ := c*(weight i:ℝ)
noncomputable abbrev wa (S : Finset (Fin 6)) : ℝ := c*(arm S:ℝ)

theorem ws_pos (i : Fin 6) : 0<ws i := by unfold ws c weight;split <;> norm_num
theorem wa_pos (S : Finset (Fin 6)) : 0<wa S := by unfold wa c arm;split <;> norm_num

theorem site_density (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (i : Fin 6) (t : ZMod p) : (sites hp W hb i).weight t≤(ws i)^2/(p:ℝ) := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases n : group i=1
  · have no (a : Fin 6) : pinSign a i=0 := by simp [pinSign,n]
    have roots : pinRoots (pins b) i=∅ := by
      ext z
      simp [pinRoots,pins,LayerFold.Exterior.extra,no]
    have h := (abs_le.mp (old_counts W hb i)).1
    rw [pinCount,roots,card_empty,pow_zero,one_mul] at h
    have big : (10:ℝ)^14≤p := by exact_mod_cast hp
    have yes : 0<((A b i).card:ℝ) := by exact_mod_cast (positive hp W hb i).card_pos
    change (if t∈A b i then ((A b i).card:ℝ)⁻¹ else 0)≤_
    split
    · rw [←one_div,div_le_div_iff₀ yes p0,one_mul]
      norm_num only [ws,c,weight,n,↓reduceIte,Int.cast_one,mul_one]
      linarith only [big,h]
    · positivity
  apply (density hp W hb i t).trans
  apply div_le_div_of_nonneg_right _ p0.le
  norm_num [ws,c,weight,n]

theorem arm_density (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (T : Finset (Fin 6)) (hT : T∈J) : ∃i∈T,∀t,(sites hp W hb i).weight t≤(wa T)^2/p := by
  by_cases z : ∃i∈T,group i=1
  · obtain ⟨i,m,g⟩ := z
    have yes : ∃ i∈T,group i=1 := ⟨i,m,g⟩
    exact ⟨i,m,fun t=>by simpa [wa,ws,weight,arm,yes,g] using site_density hp W hb i t⟩
  have hn : T.Nonempty := card_pos.mp (by have h : 2≤T.card := mem_sets2.mp hT;omega)
  obtain ⟨i,m⟩ := hn
  have n : group i≠1 := fun h=>z ⟨i,m,h⟩
  exact ⟨i,m,fun t=>by simpa [wa,ws,weight,arm,z,n] using site_density hp W hb i t⟩

def dI (i j : Fin 6) := weight i * sign i j * weight j
def aI (i : Fin 6) (T : Finset (Fin 6)) := weight i*(∏ j∈T,sign i j)*arm T
def bI (j : Fin 6) (T : Finset (Fin 6)) := weight j*(∏ i∈T,sign i j)*arm T
abbrev dR (i j : Fin 6) : ℝ := (weight i:ℝ)*D i j*weight j
noncomputable abbrev aR (p : ℕ) [Fact p.Prime] (i : Fin 6) (T : Finset (Fin 6)) : ℝ :=
    (weight i:ℝ)*rowParityCoef (p:=p) D i T*arm T
abbrev bR (j : Fin 6) (T : Finset (Fin 6)) : ℝ := (weight j:ℝ)*coefB D j T*arm T

set_option maxHeartbeats 0 in
private theorem tally : (∀i,∑j,dI i j≤12) ∧ (∀j,∑i,dI i j≤12) ∧
    (∀i,∑k,∑T∈J,aI i T*aI k T≤136) ∧ (∀i,∑k,∑T∈J,bI i T*bI k T≤136) := by decide +kernel

theorem scalar (h3 : p%4=3) (u v : Fin 6→ZMod p→ℝ) (U V : Finset (Fin 6)→ZMod p→ℝ) :
    |mForm dR J (aR p) J bR u U v V| ≤ (1943/100)*
      Real.sqrt (vectorNrm univ u^2+vectorNrm J U^2)*Real.sqrt (vectorNrm univ v^2+vectorNrm J V^2) := by
  have pos (i j : Fin 6) : 0≤D i j := by unfold D sign;split <;> norm_num
  have w0 (i : Fin 6) : (0:ℝ)≤weight i := by unfold weight;split <;> norm_num
  have s0 (T : Finset (Fin 6)) : (0:ℝ)≤arm T := by unfold arm;split <;> norm_num
  have dd (i j : Fin 6) : |dR i j|=(dI i j:ℝ) := by simp only [dR,dI,D,Int.cast_mul,abs_of_nonneg (mul_nonneg (mul_nonneg (w0 _) (pos _ _)) (w0 _))]
  have aa (i : Fin 6) (T : Finset (Fin 6)) : |aR p i T|=(aI i T:ℝ) := by
    simp only [aR,aI,rowParityCoef,abs_mul,abs_pow,PaleyGauss.chiR,chi_neg_one h3,Int.cast_neg,Int.cast_one,
      abs_neg,abs_one,one_pow,one_mul,abs_prod,abs_of_nonneg (w0 _),abs_of_nonneg (s0 _),abs_of_nonneg (pos _ _),
      Int.cast_mul,Int.cast_prod,D]
  have bb (i : Fin 6) (T : Finset (Fin 6)) : |bR i T|=(bI i T:ℝ) := by
    simp only [bR,bI,coefB,abs_mul,abs_prod,abs_of_nonneg (w0 _),abs_of_nonneg (s0 _),abs_of_nonneg (pos _ _),
      Int.cast_mul,Int.cast_prod,D]
  have op : Influence.OpBound univ univ (fun i j=>|dR i j|) 12 := by
    have H := Influence.opBound_schur (R:=univ) (C:=univ) (A:=fun i j=>|dR i j|) (fun _ _=>abs_nonneg _)
      (by norm_num : (0:ℝ)≤12) (by norm_num : (0:ℝ)≤12)
      (fun i _=>by simp only [dd]; exact_mod_cast tally.1 i) (fun j _=>by simp only [dd];exact_mod_cast tally.2.1 j)
    have h12 : √((12:ℝ)*12)=12 := by norm_num
    rwa [h12] at H
  have H := mForm_bound_odd (by omega : p≠2) dR J (aR p) J bR (by norm_num : (0:ℝ)≤12)
    (by norm_num : (0:ℝ)≤136) op (fun i=>by simp only [aa];exact_mod_cast tally.2.2.1 i)
    (fun j=>by simp only [bb];exact_mod_cast tally.2.2.2 j) u U v V
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold Star.eStar
  rw [Real.sq_sqrt (by norm_num)]
  have z : √((12:ℝ)^2+4*136)≤2686/100 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  linarith only [z]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
