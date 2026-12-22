module

public import Supplement.SelectedMiddleL10Triangles
public import Sarkozy.SignedDecomp.CompForm

/-! The four physical L10 cross characters, on the three labelled
coordinates of each half, satisfy a coarse Paley bound sufficient for
the positive cap. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10.Coarse
open Finset Sarkozy.SignedDecomp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
abbrev Triple (F : Type) := Fin 3 → F

noncomputable def edgeChar (σ : Fin 3 → Fin 3 → F) (i j : Fin 3) (x y : Triple F) : ℝ :=
  quadraticChar F (σ i j * (y j - x i))

private theorem char_le (σ : Fin 3 → Fin 3 → F) (i j : Fin 3) (x y : Triple F) : |edgeChar σ i j x y| ≤ 1 :=
  chi_abs_le _

private theorem factor_le (σ : Fin 3 → Fin 3 → F) (i j : Fin 3) (x y : Triple F) :
    |1+edgeChar σ i j x y| ≤ 2 :=
  (abs_add_le _ _).trans (by norm_num; linarith [char_le σ i j x y])

noncomputable def crossProduct (σ : Fin 3 → Fin 3 → F) (x y : Triple F) : ℝ :=
  (1+edgeChar σ 1 0 x y)*(1+edgeChar σ 0 1 x y)*(1+edgeChar σ 2 1 x y)*(1+edgeChar σ 1 2 x y)

open scoped BigOperators

theorem product_form (hodd : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (σ : Fin 3 → Fin 3 → F) (g f : Triple F → ℝ) :
    |∑ x, ∑ y, g x * (crossProduct σ x y-1) * f y| ≤
      15*(Real.sqrt (Fintype.card F)*(Fintype.card F:ℝ)^2)*(nrm g*nrm f) := by
  let T0 := fun x y : Triple F => edgeChar σ 1 0 x y*(1+edgeChar σ 0 1 x y)*(1+edgeChar σ 2 1 x y)*(1+edgeChar σ 1 2 x y)
  let M0 := fun (x y : Triple F) (a : F) => ((quadraticChar F (σ 1 0):ℤ):ℝ)*(1+edgeChar σ 0 1 (Function.update x 1 a) y)*(1+edgeChar σ 2 1 (Function.update x 1 a) y)*(1+edgeChar σ 1 2 (Function.update x 1 a) y)
  have hM0 (x y : Triple F) (a : F) : |M0 x y a| ≤ 8 := by
    simp only [M0,abs_mul]
    calc
      _ ≤ (1:ℝ)*2*2*2 := by gcongr <;> first | exact chi_abs_le _ | exact factor_le _ _ _ _ _
      _ = _ := by norm_num
  have hh0 := separable_bound hodd h3 1 0 T0 M0 (fun _ _ _ => 1) (c₁:=8) (c₂:=1) hM0 (fun _ _ _ => by norm_num) (fun x y a b => by
    simp (config := { decide := true }) only [T0,M0,edgeChar,Function.update_apply,↓reduceIte,map_mul,Int.cast_mul]
    ring) g f
  let T1 := fun x y : Triple F => edgeChar σ 0 1 x y*(1+edgeChar σ 2 1 x y)*(1+edgeChar σ 1 2 x y)
  let M1 := fun (x y : Triple F) (b : F) => ((quadraticChar F (σ 0 1):ℤ):ℝ)*(1+edgeChar σ 2 1 x (Function.update y 1 b))*(1+edgeChar σ 1 2 x (Function.update y 1 b))
  have hM1 (x y : Triple F) (b : F) : |M1 x y b| ≤ 4 := by
    simp only [M1,abs_mul]
    calc
      _ ≤ (1:ℝ)*2*2 := by gcongr <;> first | exact chi_abs_le _ | exact factor_le _ _ _ _ _
      _ = _ := by norm_num
  have hh1 := separable_bound hodd h3 0 1 T1 (fun _ _ _ => 1) M1 (c₁:=1) (c₂:=4) (fun _ _ _ => by norm_num) hM1 (fun x y a b => by
    simp (config := { decide := true }) only [T1,M1,edgeChar,Function.update_apply,↓reduceIte,map_mul,Int.cast_mul]
    ring) g f
  let T2 := fun x y : Triple F => edgeChar σ 2 1 x y*(1+edgeChar σ 1 2 x y)
  let M2 := fun (x y : Triple F) (a : F) => ((quadraticChar F (σ 2 1):ℤ):ℝ)*(1+edgeChar σ 1 2 (Function.update x 2 a) y)
  have hM2 (x y : Triple F) (a : F) : |M2 x y a| ≤ 2 := by
    simp only [M2,abs_mul]
    calc
      _ ≤ (1:ℝ)*2 := by gcongr <;> first | exact chi_abs_le _ | exact factor_le _ _ _ _ _
      _ = _ := by norm_num
  have hh2 := separable_bound hodd h3 2 1 T2 M2 (fun _ _ _ => 1) (c₁:=2) (c₂:=1) hM2 (fun _ _ _ => by norm_num) (fun x y a b => by
    simp (config := { decide := true }) only [T2,M2,edgeChar,Function.update_apply,↓reduceIte,map_mul,Int.cast_mul]
    ring) g f
  let T3 := fun x y : Triple F => edgeChar σ 1 2 x y
  let M3 := fun (x y : Triple F) (a : F) => ((quadraticChar F (σ 1 2):ℤ):ℝ)
  have hM3 (x y : Triple F) (a : F) : |M3 x y a| ≤ 1 := by
    exact chi_abs_le _
  have hh3 := separable_bound hodd h3 1 2 T3 M3 (fun _ _ _ => 1) (c₁:=1) (c₂:=1) hM3 (fun _ _ _ => by norm_num) (fun x y a b => by
    simp (config := { decide := true }) only [T3,M3,edgeChar,Function.update_apply,↓reduceIte,map_mul,Int.cast_mul]
    ring) g f
  have split : (∑ x, ∑ y, g x * (crossProduct σ x y-1) * f y) =
      (∑ x, ∑ y, g x*T0 x y*f y) + (∑ x, ∑ y, g x*T1 x y*f y) +
      (∑ x, ∑ y, g x*T2 x y*f y) + (∑ x, ∑ y, g x*T3 x y*f y) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    dsimp [T0,T1,T2,T3,crossProduct]
    ring
  rw [split]
  let q := fun T : Triple F → Triple F → ℝ => ∑ x, ∑ y, g x*T x y*f y
  have hAB := abs_add_le (q T0) (q T1)
  have hABC := abs_add_le (q T0+q T1) (q T2)
  have hABCD := abs_add_le (q T0+q T1+q T2) (q T3)
  dsimp only [q] at hAB hABC hABCD
  linarith only [hAB,hABC,hABCD,hh0,hh1,hh2,hh3]

private theorem product_abs (σ : Fin 3 → Fin 3 → F) (x y : Triple F) : |crossProduct σ x y| ≤ 16 := by
  unfold crossProduct
  simp only [abs_mul]
  calc _ ≤ (2:ℝ)*2*2*2 := by gcongr <;> exact factor_le _ _ _ _ _
       _ = _ := by norm_num

noncomputable def collision (σ : Fin 3 → Fin 3 → F) (x y : Triple F) : ℝ :=
  if Disjoint (univ.image x) (univ.image y) then 0 else crossProduct σ x y

private theorem collision_pointwise (σ : Fin 3 → Fin 3 → F) (x y : Triple F) :
    |collision σ x y| ≤ 16 * (∑ i : Fin 3, ∑ j : Fin 3, if x i=y j then 1 else 0) := by
  unfold collision
  split_ifs with hd
  · rw [abs_zero]
    positivity
  · obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,he⟩ := mem_image.mp hb
    apply (product_abs σ x y).trans
    apply le_mul_of_one_le_right (by norm_num)
    have h₁ : (1:ℝ) ≤ ∑ k : Fin 3, if x i = y k then 1 else 0 := by
      calc 1 = (if x i=y j then (1:ℝ) else 0) := by rw [ite_eq_left he.symm]
           _ ≤ _ := single_le_sum (f := fun k => if x i = y k then (1:ℝ) else 0) (fun _ _ => by positivity) (mem_univ _)
    exact h₁.trans (single_le_sum (f := fun a => ∑ k : Fin 3, if x a = y k then (1:ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ _))

theorem collision_form (σ : Fin 3 → Fin 3 → F) (g f : Triple F → ℝ) :
    |∑ x, ∑ y, g x*collision σ x y*f y| ≤ 144*(Fintype.card F:ℝ)^2*(nrm g*nrm f) := by
  apply schur_bound _ (by positivity)
  · intro x
    refine (sum_le_sum fun y _ => collision_pointwise σ x y).trans_eq ?_
    rw [← mul_sum,sum_comm]
    simp only [sum_comm (s:=univ) (t:=univ) (f:=fun (y : Triple F) (j : Fin 3) => _)]
    have hc (i j : Fin 3) : (∑ y : Triple F, if x i=y j then (1:ℝ) else 0) = (Fintype.card F:ℝ)^2 := by
      simpa only [eq_comm] using (card_coord j (x i))
    simp only [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  · intro y
    refine (sum_le_sum fun x _ => collision_pointwise σ x y).trans_eq ?_
    rw [← mul_sum,sum_comm]
    simp only [sum_comm (s:=univ) (t:=univ) (f:=fun (x : Triple F) (j : Fin 3) => _)]
    simp only [card_coord,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring

end Sarkozy.RecordInduction.MiddleRoot.L10.Coarse
