module

public import Supplement.SelectedMiddleL21Normalization
public import Sarkozy.MiddlePrimeInputs.RouteRplus

/-! Explicit completions at the six physical L21 pivots. The orbit order
uses the two unpinned members of the pivot triangle, followed by the other
triangle. The graded products control both the pivot and full densities. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21.Phase
open Finset Sarkozy.Cuts Sarkozy.SpectralD.Cx Sarkozy.Labellings Sarkozy.MiddlePrimeInputs
open Sarkozy.SpectralC Sarkozy.MiddleCertificates

noncomputable abbrev D := withOrder .l21 (ordMid .l21)
abbrev V := MidCut.l21.Vertex
noncomputable def order (k : Half) : List V :=
  ([2,4,1,3,5] : List (ZMod 6)).map fun u => (k.val.1+u,1)

theorem valid_order : (∀ k,(order k).Nodup) ∧ (∀ k w, w ∈ fixSet D k ∨ w ∈ order k) ∧
    (∀ k,∀ w ∈ order k,w ∉ fixSet D k) := by decide +kernel

private noncomputable def degrees : Finset V → List V → List ℕ
  | _, [] => []
  | A, v::l => nbrCount D.G A v :: degrees (insert v A) l

private theorem degree_table : ∀ k,degrees (fixSet D k) (order k) = [3,4,2,3,4] := by decide +kernel

private theorem upper_degrees (p : ℝ) (l : List V) (A : Finset V) :
    upperProd D.G p A l = ((degrees A l).map (stepUpper p)).prod := by
  induction l generalizing A with
  | nil => rfl
  | cons v l ih => simp only [upperProd,degrees,List.map_cons,List.prod_cons,ih]

private theorem lower_degrees (p : ℝ) (l : List V) (A : Finset V) :
    lowerProd D.G p 12 A l = ((degrees A l).map (stepLower p 12)).prod := by
  induction l generalizing A with
  | nil => rfl
  | cons v l ih => simp only [lowerProd,degrees,List.map_cons,List.prod_cons,ih]

noncomputable def fullRatio (p : ℝ) : ℝ :=
  2^D.mcross * (∏ j,stepUpper p (D.tdeg j)) /
    ((1-767/p)*∏ j,stepLower p 12 (D.t0deg j))

private theorem lower_unfold {s : ℝ} (hs : 4096 ≤ s) (t : ℕ) (ht : t≤4) :
    stepLower (s^2) 12 t = ((s^2-(gradedA t*s+gradedB t))-2^t*12)/2^t := by
  have hpos := stepLower_pos (q:=s^2) (by nlinarith only [hs,mul_self_le_mul_self (by norm_num : (0:ℝ)≤4096) hs]) (nn:=12) le_rfl ht
  rw [stepLower,softError,Real.sqrt_sq (by linarith only [hs])] at hpos ⊢
  exact max_eq_right (lt_of_not_ge (fun h => by rw [max_eq_left h] at hpos; exact (lt_irrefl 0 hpos))).le

private theorem lower_den {s : ℝ} (hs : 4096 ≤ s) :
    0 < s ∧ 0 < s^2-767 ∧ 0 < s^2-12 ∧ 0 < s^2-24 ∧ 0 < s^2-49 ∧
    0 < s^2-(2*s+3)-96 ∧ 0 < s^2-(10*s+7)-192 := by
  let v := s-4096
  have hv : 0≤v := by dsimp [v]; linarith only [hs]
  have he : s = v+4096 := by dsimp [v]; ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [he] <;> ring_nf <;> positivity

private theorem pivot_scalar {s : ℝ} (hs : 4096 ≤ s) :
    (([3,4,2,3,4] : List ℕ).map (stepUpper (s^2))).prod /
      (([3,4,2,3,4] : List ℕ).map (stepLower (s^2) 12)).prod ≤ 1+56/s := by
  obtain ⟨h0,_,_,_,h2,h3,h4⟩ := lower_den hs
  have hl (t : ℕ) (ht : t≤4) : 0 < stepLower (s^2) 12 t := stepLower_pos
    (by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤4096) hs]) le_rfl ht
  rw [div_le_iff₀ (by
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    positivity [hl 2 (by decide),hl 3 (by decide),hl 4 (by decide)])]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    lower_unfold hs 3 (by decide),lower_unfold hs 4 (by decide),lower_unfold hs 2 (by decide),
    stepUpper,softError,Real.sqrt_sq h0.le]
  norm_num [gradedA,gradedB]
  field_simp
  let v := s-4096
  have hv : 0 ≤ v := by dsimp [v]; linarith only [hs]
  have he : s=v+4096 := by dsimp [v]; ring
  rw [he]; apply sub_nonneg.mp; ring_nf; positivity

private theorem full_scalar {s : ℝ} (hs : 4096 ≤ s) : fullRatio (s^2) ≤ 1+27/s := by
  obtain ⟨h0,h767,h0',h1,h2,_,_⟩ := lower_den hs
  have hε : 0 < 1-767/s^2 := by rw [sub_pos,div_lt_one (sq_pos_of_pos h0)]; linarith only [h767]
  rw [fullRatio,div_le_iff₀ (mul_pos hε (prod_pos fun j _ => stepLower_pos
    (by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤4096) hs]) le_rfl (t0deg_le _ _ j))),
    mcross_mid,prod_tdeg_ordMid,prod_t0deg_ordMid]
  norm_num only [tList,t0List,mcrossVal,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    lower_unfold hs 0 (by decide),lower_unfold hs 1 (by decide),lower_unfold hs 2 (by decide),
    stepUpper,softError,Real.sqrt_sq h0.le]
  norm_num [gradedA,gradedB]
  field_simp
  let v := s-4096
  have hv : 0≤v := by dsimp [v]; linarith only [hs]
  have he : s=v+4096 := by dsimp [v]; ring
  rw [he]; apply sub_nonneg.mp; ring_nf; positivity

theorem pivot_price {p : ℕ} [Fact p.Prime] (hp : 2^24 ≤ p) (k : Half) :
    1 ≤ Rprime p D 12 order k ∧ Rprime p D 12 order k ≤ 1+56*rp p := by
  have h0 : (0:ℝ)≤p := Nat.cast_nonneg _
  have hs : 4096 ≤ Real.sqrt (p:ℝ) := (Real.le_sqrt (by norm_num) h0).mpr (by exact_mod_cast hp)
  rw [Rprime,ZMod.card,upper_degrees,lower_degrees,degree_table]
  refine ⟨le_max_left _ _,max_le ?_ ?_⟩
  · apply le_add_of_nonneg_right; unfold rp; positivity
  · have h := pivot_scalar hs
    rwa [Real.sq_sqrt h0,div_eq_mul_inv] at h

theorem full_price {p : ℕ} (hp : 2^24 ≤ p) : fullRatio p ≤ 1+27*rp p := by
  have h0 : (0:ℝ)≤p := Nat.cast_nonneg _
  have hs : 4096 ≤ Real.sqrt (p:ℝ) := (Real.le_sqrt (by norm_num) h0).mpr (by exact_mod_cast hp)
  have h := full_scalar hs
  rwa [Real.sq_sqrt h0,div_eq_mul_inv] at h

end Sarkozy.RecordInduction.MiddleRoot.L21.Phase
