module

public import Supplement.MiddleFoldMarginalsLaw

/-! Marginal densities of the one-layer folded law, relative to the genuine
matching reference after conditioning on its middle label. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow.FoldOne

open Finset Sarkozy.Labellings Sarkozy.FiveType Sarkozy.PartV Sarkozy.BlockRows Sarkozy.TailCorr

variable {p : ℕ} [Fact p.Prime]

private theorem matching_weight (hp : 3 < p)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 1))).Nonempty) (b x : Label p) :
    (nubOf (primeLaw p (matchGraph (Fin 1)) hE) b).weight x =
      if x ≠ b then ((p:ℝ)-1)⁻¹ else 0 := by
  let G := matchGraph (Fin 1)
  let π := primeLaw p G hE
  let c := 1 / ((injLabellings (ZMod p) G).card:ℝ)
  have hw (ω) : π.weight ω = if JInj ω then c else 0 := by
    rw [show π = primeLaw p G hE from rfl, objLaw_weight]
    change (if (fun z : Fin 3 × Fin 1 => ω z.1 z.2) ∈ injLabellings (ZMod p) G then _ else _) = _
    rw [if_congr (mem_inj_noEdge G (fun e => by simp [G,matchGraph]) _) rfl rfl]
    rfl
  have hc : 0 < c := by
    have : 0 < ((injLabellings (ZMod p) G).card:ℝ) := by exact_mod_cast hE.card_pos
    dsimp [c]; positivity
  have hA : cntA (ZMod p) (Fin 1) = p-1 := by simp [cntA, ZMod.card]
  have hM : cntM (ZMod p) (Fin 1) = p-2 := by simp [cntM, ZMod.card]
  have hinj (a : Label p) : Function.Injective a := fun _ _ _ => Subsingleton.elim _ _
  have hinj2 : JInj ![x,b] ↔ x ≠ b := by
    rw [inj2_iff]
    simp only [hinj, true_and, Fin.forall_fin_one, mem_image, mem_univ, true_and, Fin.exists_fin_one]
    constructor
    · intro h e; exact h (congrFun e.symm 0)
    · intro h e; apply h; funext i; obtain rfl := Subsingleton.elim i 0; exact e.symm
  have hh := nub_eq π hw hc (by rw [hM]; omega) (by rw [hA]; omega) (hinj b) x
  have hp1 : 1 ≤ p := by omega
  simpa only [π, hinj2, hA, Nat.cast_sub hp1, Nat.cast_one] using hh

private theorem sum_row (hF : (injLabellings (ZMod p) (foldGraph (Fin 1))).Nonempty)
    (b : Label p) (hb : (nuOf (primeLaw p (foldGraph (Fin 1)) hF)).weight b ≠ 0) (x : Label p) :
    ∑ y, (BlockRows.condLaw (primeLaw p (foldGraph (Fin 1)) hF) b).weight (x,y) =
      if x ≠ b then jointMass hF b * (row b x).card else 0 := by
  simp_rw [conditional_weight hF b hb]
  by_cases hx : x = b
  · simp [hx]
  · rw [ite_eq_left hx]
    calc _ = ∑ y, if y ∈ row b x then jointMass hF b else 0 := by
             apply sum_congr rfl
             intro y _
             apply if_congr _ rfl rfl
             simp only [row, mem_erase, mem_filter, mem_univ, true_and]
             tauto
         _ = _ := by rw [sum_ite_const]; simp

private theorem sum_col (hF : (injLabellings (ZMod p) (foldGraph (Fin 1))).Nonempty)
    (b : Label p) (hb : (nuOf (primeLaw p (foldGraph (Fin 1)) hF)).weight b ≠ 0) (y : Label p) :
    ∑ x, (BlockRows.condLaw (primeLaw p (foldGraph (Fin 1)) hF) b).weight (x,y) =
      if y ≠ b then jointMass hF b * (col b y).card else 0 := by
  simp_rw [conditional_weight hF b hb]
  by_cases hy : y = b
  · simp [hy]
  · rw [ite_eq_left hy]
    calc _ = ∑ x, if x ∈ col b y then jointMass hF b else 0 := by
             apply sum_congr rfl
             intro x _
             apply if_congr _ rfl rfl
             simp only [col, mem_erase, mem_filter, mem_univ, true_and]
             tauto
         _ = _ := by rw [sum_ite_const]; simp

private theorem density_bounds {N lo hi c d : ℝ} (hc : 0 ≤ c) (hN : 0 < N)
    (hlo : 0 < lo) (hhi : 0 < hi) (hcL : N*(c*lo) ≤ 1) (hcU : 1 ≤ N*(c*hi))
    (hdL : lo ≤ d) (hdU : d ≤ hi) :
    (hi/lo)⁻¹ ≤ N*(c*d) ∧ N*(c*d) ≤ hi/lo := by
  have hc' : 0 ≤ N*c := mul_nonneg hN.le hc
  rw [inv_div, div_le_iff₀ hhi, le_div_iff₀ hlo]
  constructor
  · calc lo ≤ lo*(N*(c*hi)) := le_mul_of_one_le_right hlo.le hcU
         _ = ((N*c)*lo)*hi := by ring
         _ ≤ ((N*c)*d)*hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdL hc') hhi.le
         _ = _ := by ring
  · calc N*(c*d)*lo ≤ N*(c*hi)*lo :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdU hc) hN.le) hlo.le
         _ = hi*(N*(c*lo)) := by ring
         _ ≤ hi := mul_le_of_le_one_right hhi.le hcL

/-- The fold row and column densities, including their bounds away from the support
of the matching marginal (where both may be chosen to equal one). -/
theorem densities (hp : 3 < p)
    (hE : (injLabellings (ZMod p) (matchGraph (Fin 1))).Nonempty)
    (hF : (injLabellings (ZMod p) (foldGraph (Fin 1))).Nonempty) (b : Label p)
    (hb : (nuOf (primeLaw p (matchGraph (Fin 1)) hE)).weight b ≠ 0) :
    ∃ rL rR : Label p → ℝ, Cuts.HasMarginalDensities
      (nubOf (primeLaw p (matchGraph (Fin 1)) hE) b)
      (BlockRows.condLaw (primeLaw p (foldGraph (Fin 1)) hF) b) rL rR ∧
      ∀ x, ((rowR₁ p)⁻¹ ≤ rL x ∧ rL x ≤ rowR₁ p) ∧ ((rowR₁ p)⁻¹ ≤ rR x ∧ rR x ≤ rowR₁ p) := by
  have hbF := (primeMid_one p hE hF b).trans_ne hb
  let N := (p:ℝ)-1
  let lo := ((p:ℝ)-3)/2
  let hi := ((p:ℝ)-1)/2
  let c := jointMass hF b
  let μ := BlockRows.condLaw (primeLaw p (foldGraph (Fin 1)) hF) b
  let S := (univ : Finset (Label p)).erase b
  have hp' : (3:ℝ) < p := by exact_mod_cast hp
  have hN : 0 < N := by dsimp [N]; linarith
  have hlo : 0 < lo := by dsimp [lo]; linarith
  have hhi : 0 < hi := by dsimp [hi]; linarith
  have hc : 0 ≤ c := (jointMass_pos hF b hbF).le
  have hCard : (S.card:ℝ) = N := by
    have hh : S.card = p-1 := by simp [S, ZMod.card]
    rw [hh, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hsum : ∑ x ∈ S, c * (row b x).card = 1 := by
    have ht := μ.total
    rw [Fintype.sum_prod_type] at ht
    simp_rw [show ∀ x, (∑ y, μ.weight (x,y)) = if x ≠ b then c * (row b x).card else 0 from
      sum_row hF b hbF] at ht
    rw [← sum_filter] at ht
    have hset : (univ.filter fun x : Label p => x ≠ b) = S := by ext x; simp [S]
    rwa [hset] at ht
  have hscaled (t : ℝ) : ∑ _x ∈ S, c*t = N*(c*t) := by simp [hCard]
  have hcL : N*(c*lo) ≤ 1 := by
    rw [← hscaled, ← hsum]
    exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (row_degree hp b x).1 hc)
  have hcU : 1 ≤ N*(c*hi) := by
    rw [← hscaled, ← hsum]
    exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (row_degree hp b x).2 hc)
  have hr : rowR₁ p = hi/lo := by
    unfold rowR₁ hi lo
    field_simp [show (p:ℝ)-3 ≠ 0 by linarith]
  have h1 : 1 ≤ hi/lo := (one_le_div hlo).mpr (by dsimp [hi,lo]; linarith)
  let r := fun (d : Label p → ℕ) (x : Label p) => if x ≠ b then N*(c*d x) else 1
  refine ⟨r (fun x => (row b x).card), r (fun y => (col b y).card), ⟨?_,?_⟩,?_⟩
  · intro f
    unfold FiniteLaw.expect
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    change (∑ y, μ.weight (x,y) * f x) = _
    rw [← sum_mul, sum_row _ _ hbF, matching_weight hp hE]
    by_cases hx : x ≠ b
    · simp only [r, ite_eq_left hx, N, c]
      field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
    · simp [r,hx]
  · intro f
    unfold FiniteLaw.expect
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro x _
    change (∑ y, μ.weight (y,x) * f x) = _
    rw [← sum_mul, sum_col _ _ hbF, matching_weight hp hE]
    by_cases hx : x ≠ b
    · simp only [r, ite_eq_left hx, N, c]
      field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
    · simp [r,hx]
  · intro x
    rw [hr]
    by_cases hx : x = b
    · simpa [r,hx] using And.intro (And.intro (inv_le_one_of_one_le₀ h1) h1)
                                  (And.intro (inv_le_one_of_one_le₀ h1) h1)
    · simp only [r, ite_eq_left hx]
      exact ⟨density_bounds hc hN hlo hhi hcL hcU (row_degree hp b x).1 (row_degree hp b x).2,
        density_bounds hc hN hlo hhi hcL hcU (col_degree hp b x).1 (col_degree hp b x).2⟩

end Sarkozy.RecordInduction.MiddleRow.FoldOne
