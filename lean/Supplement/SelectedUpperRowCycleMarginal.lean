module

public import Supplement.SelectedUpperRowCycleDegrees
public import Sarkozy.PartVLaws.TailSchur

/-! Repeated and forbidden labels cost at most 3000/p in each raw six-cycle marginal. -/
@[expose] public section

open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Peyre

variable {p : ℕ} [Fact p.Prime]

private theorem pin_mem (M : Finset (ZMod p)) (x : Fin 3 → ZMod p) :
    x ∈ triples M ↔ Function.Injective x ∧ ∀ j, x j ∉ M := by
  simp [triples,mem_pinLab_iff,noPins]

private theorem avoid (M : Finset (ZMod p)) (x y : Fin 3 → ZMod p) :
    y ∈ triples (M ∪ univ.image x) ↔ y ∈ triples M ∧ ¬∃ i j, x i = y j := by
  simp only [pin_mem,mem_union,not_or,mem_image,mem_univ,true_and,not_exists]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨h,fun j => (k j).1⟩,fun i j => (k j).2 i⟩
  · rintro ⟨⟨h,k⟩,c⟩
    exact ⟨h,fun j => ⟨k j,fun i => c i j⟩⟩

private theorem erase_degree (M : Finset (ZMod p)) (rev : Bool) (x y : Fin 3 → ZMod p) :
    ind (fun z => z∈triples M) y * Coll.rawKer (orient rev) x y =
      ind (fun z => z∈triples (M ∪ univ.image x)) y * bulk rev x y := by
  classical
  unfold Coll.rawKer bulk
  simp only [Peyre.ind,avoid]
  by_cases h : y∈triples M <;> by_cases h' : ∃ i j, x i=y j <;> simp [h,h']

private theorem scalar (q P P' V : ℝ) (hq0 : 0≤q) (hq : q≤1/1000000)
    (hP : 0<P) (hP1 : P≤1) (hPl : 1-36*q ≤ P) (hP'l : 1-36*q ≤ P')
    (hl : (1-q)^3 - 64*(1-P') ≤ V) (hu : V≤(1-q)^3) :
    |V/P-1| ≤ 3000*q := by
  have h1 : 1-3*q ≤ (1-q)^3 := by nlinarith [mul_nonneg (sq_nonneg q) (show 0≤3-q by linarith)]
  have h2 : (1-q)^3 ≤ 1 := by
    simpa using (pow_le_pow_left₀ (by linarith : 0≤1-q) (by linarith : 1-q≤1) 3)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hP]
    have h := mul_le_mul_of_nonneg_left hP1 (by linarith : 0≤-(3000*q)+1)
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hP]
    have h := mul_le_mul_of_nonneg_left hPl (by linarith : 0≤3000*q+1)
    nlinarith [mul_le_mul_of_nonneg_right hq hq0]

theorem marginal (hp : 10^14 ≤ p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (M : Finset (ZMod p)) (hM : M.card ≤ 3) (μ : FiniteLaw (Fin 3 → ZMod p))
    (hμ : ∀ x, μ.weight x = if x ∈ triples M then ((triples M).card:ℝ)⁻¹ else 0)
    (rev : Bool) (x : Fin 3 → ZMod p) (hx : μ.weight x≠0) :
    |μ.expect (Coll.rawKer (orient rev) x)-1| ≤ 3000*(√(p:ℝ))⁻¹^2 := by
  let lam := productLaw p
  let I := fun y => y∈triples M
  let M' := M ∪ univ.image x
  let I' := fun y => y∈triples M'
  let q := (√(p:ℝ))⁻¹^2
  let B := bulk rev x
  have hq0 : 0≤q := sq_nonneg _
  have hq : q≤1/1000000 := (pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ)))
    (inv_sqrt_le hp) 2).trans (by norm_num)
  have hs : x∈triples M := by by_contra h; rw [hμ,ite_eq_right h] at hx; exact hx rfl
  have hm : lam.expect B = (1-q)^3 := by
    rw [bulk_mass h3 _ _ (pin_mem M x |>.mp hs).1]
    simp only [q,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have hMc : M'.card ≤ 6 := by
    have h := card_union_le M (univ.image x)
    have h' : (univ.image x).card ≤ 3 := (card_image_le).trans (by simp)
    dsimp only [M']
    omega
  have hP : 0<prob lam I := product_pos hp W M (by omega)
  have hP1 : prob lam I≤1 := (lam.expect_mono (ind_le_one I)).trans_eq (lam.expect_const 1)
  have hV1 := lam.expect_mono (f:=fun y => ind I' y*B y) (g:=B) (fun y =>
    mul_le_of_le_one_left (bulk_bounds rev x y).1 (ind_le_one I' y))
  have hV2 := lam.expect_mono (f:=fun y => B y-ind I' y*B y)
    (g:=fun y => 64*(1-ind I' y)) (fun y => by
      have h := mul_le_mul_of_nonneg_right (bulk_bounds rev x y).2
        (sub_nonneg.mpr (ind_le_one I' y))
      dsimp only [B]
      linarith)
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const_mul,FiniteLaw.expect_sub,FiniteLaw.expect_const] at hV2
  rw [referenceLaw M μ hμ hP,cond_expect]
  change |lam.expect (fun y => ind I y * Coll.rawKer (orient rev) x y)/prob lam I-1| ≤ _
  rw [show (fun y => ind I y*Coll.rawKer (orient rev) x y)=(fun y => ind I' y*B y) from
    funext (erase_degree M rev x)]
  apply scalar q (prob lam I) (prob lam I') _ hq0 hq hP hP1
    (product_mass hp W _ (by omega)) (product_mass hp W M' hMc)
  · change lam.expect (fun y => B y)-lam.expect (fun y => ind I' y*B y) ≤ 64*(1-prob lam I') at hV2
    change lam.expect B-lam.expect (fun y => ind I' y*B y) ≤ 64*(1-prob lam I') at hV2
    linarith
  · exact hV1.trans_eq hm

end Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE
