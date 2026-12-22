module

public import Supplement.MiddleRowMatching
public import Sarkozy.Labellings.ClassThreeDensity

/-! The row and column fibres of the actual two-layer folded conditional law,
read as the ordered pairs counted by the class-three completion estimates. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow.FoldTwo

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.FiveType Sarkozy.BlockRows
  Sarkozy.TailCorr Sarkozy.TraceMixing

abbrev Label (p : ℕ) := Fin 2 → ZMod p

variable {p : ℕ} [Fact p.Prime]

private def feasible (x b y : Label p) : Prop :=
  (fun z : Fin 3 × Fin 2 => ![x,b,y] z.1 z.2) ∈ injLabellings (ZMod p) (foldGraph (Fin 2))

private noncomputable instance (x b y : Label p) : Decidable (feasible x b y) :=
  inferInstanceAs (Decidable ((fun z : Fin 3 × Fin 2 => ![x,b,y] z.1 z.2) ∈
    injLabellings (ZMod p) (foldGraph (Fin 2))))

private def arcs (x y : Label p) : Prop :=
  ∀ i j, quadraticChar (ZMod p) (y j - x i) = 1

private theorem feasible_iff (x b y : Label p) :
    feasible x b y ↔ JInj ![x,b] ∧ JInj ![y,b] ∧ arcs x y := by
  unfold feasible
  rw [mem_injLabellings_iff_feasible]
  constructor
  · intro h
    have hi : JInj ![x,b,y] := fun a c e => h.1 a (mem_univ _) c (mem_univ _) e
    obtain ⟨hxb, hiy, hay⟩ := (inj3_iff x b y).mp hi
    have hyb : JInj ![y,b] := (inj2_iff y b).mpr ⟨((inj2_iff x b).mp hxb).1, hiy, by
      intro j hmem
      obtain ⟨k,_,hk⟩ := mem_image.mp hmem
      exact hay j (mem_image.mpr ⟨(1,k),mem_univ _,hk⟩)⟩
    exact ⟨hxb,hyb, fun i j => h.2 ((0,i),(2,j)) ((mem_foldGraph _ _).mpr ⟨rfl,rfl⟩)
      (mem_univ _) (mem_univ _)⟩
  · rintro ⟨hxb,hyb,ha⟩
    obtain ⟨_,hiy,hab⟩ := (inj2_iff y b).mp hyb
    have hi : JInj ![x,b,y] := (inj3_iff x b y).mpr ⟨hxb,hiy,by
      intro j hmem
      obtain ⟨⟨i,k⟩,_,hk⟩ := mem_image.mp hmem
      fin_cases i
      · exact (ne_of_chi_eq_one (ha k j)) hk.symm
      · exact hab j (mem_image.mpr ⟨k,mem_univ _,hk⟩)⟩
    refine ⟨fun a _ c _ e => hi e, ?_⟩
    rintro ⟨⟨a,i⟩,c,j⟩ h _ _
    obtain ⟨rfl,rfl⟩ := (mem_foldGraph _ _).mp h
    exact ha i j

omit [Fact p.Prime] in
private theorem inj_two (x : Label p) : Function.Injective x ↔ x 0 ≠ x 1 := by
  constructor
  · intro h he; exact (by decide : (0:Fin 2) ≠ 1) (h he)
  · intro h i j e
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]

omit [Fact p.Prime] in
private theorem valid (x b : Label p) : JInj ![x,b] ↔ b 0 ≠ b 1 ∧ x 0 ≠ x 1 ∧
    (x 0 ≠ b 0 ∧ x 0 ≠ b 1) ∧ (x 1 ≠ b 0 ∧ x 1 ≠ b 1) := by
  have av (z : ZMod p) : z ∉ univ.image b ↔ z ≠ b 0 ∧ z ≠ b 1 := by
    simp only [mem_image, mem_univ, true_and, Fin.exists_fin_two, not_or]
    exact and_congr ne_comm ne_comm
  rw [inj2_iff]
  simp only [inj_two, Fin.forall_fin_two, av]

private theorem as_completion (x b y : Label p) :
    feasible x b y ↔ JInj ![x,b] ∧ (y 0,y 1) ∈ completions (b 0) (b 1) (x 0) (x 1) := by
  rw [feasible_iff]
  by_cases h : JInj ![x,b]
  · have hb := ((valid x b).mp h).1
    simp only [h, true_and, valid, arcs, Fin.forall_fin_two, completions, mem_offDiag,
      mem_sdiff, mem_filter, mem_univ, mem_insert, mem_singleton, not_or]
    tauto
  · simp [h]

private theorem valid_neg (x b : Label p) : JInj ![-x,-b] ↔ JInj ![x,b] := by
  have hn (u v : ZMod p) : -u ≠ -v ↔ u ≠ v := not_congr (show -u = -v ↔ u = v from neg_inj)
  simp only [valid, Pi.neg_apply, hn]

private theorem reflected (x b y : Label p) : feasible x b y ↔ feasible (-y) (-b) (-x) := by
  have negsub (u v : ZMod p) : -u - -v = v-u := neg_sub_neg u v
  have ha : arcs (-y) (-x) ↔ arcs x y := by
    constructor <;> intro h i j <;> simpa only [Pi.neg_apply, negsub] using h j i
  rw [feasible_iff, feasible_iff, valid_neg, valid_neg, ha]
  tauto

noncomputable def jointMass (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (b : Label p) : ℝ := (1 / ((injLabellings (ZMod p) (foldGraph (Fin 2))).card : ℝ)) /
      (nuOf (primeLaw p (foldGraph (Fin 2)) hF)).weight b

theorem jointMass_pos (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (b : Label p) (hb : (nuOf (primeLaw p (foldGraph (Fin 2)) hF)).weight b ≠ 0) :
    0 < jointMass hF b := by
  have hn : 0 < ((injLabellings (ZMod p) (foldGraph (Fin 2))).card : ℝ) := by exact_mod_cast hF.card_pos
  have hm := lt_of_le_of_ne ((nuOf (primeLaw p (foldGraph (Fin 2)) hF)).nonneg b) hb.symm
  unfold jointMass
  positivity

private theorem weight (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (b : Label p) (hb : (nuOf (primeLaw p (foldGraph (Fin 2)) hF)).weight b ≠ 0) (x y : Label p) :
    (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) b).weight (x,y) =
      if feasible x b y then jointMass hF b else 0 := by
  rw [BlockRows.condLaw_weight _ hb, objLaw_weight]
  change (if feasible x b y then 1 / ((injLabellings (ZMod p) (foldGraph (Fin 2))).card:ℝ) else 0) /
    (nuOf (primeLaw p (foldGraph (Fin 2)) hF)).weight b = _
  by_cases h : feasible x b y
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, zero_div]

private theorem weighted_count (e : Label p ≃ ZMod p × ZMod p)
    (A : Finset (ZMod p × ZMod p)) (c : ℝ) :
    (∑ y, if e y ∈ A then c else 0) = c * A.card := by
  rw [Fintype.sum_equiv e _ (fun v => if v ∈ A then c else 0) (fun _ => rfl), sum_ite_const]
  simp

/-- On an admissible left row the conditional marginal mass is proportional to
the class-three completion count. It vanishes outside those rows. -/
theorem row_weight (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (b : Label p) (hb : (nuOf (primeLaw p (foldGraph (Fin 2)) hF)).weight b ≠ 0)
    (x : Label p) :
    (∑ y, (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) b).weight (x,y)) =
      if JInj ![x,b] then jointMass hF b * (completions (b 0) (b 1) (x 0) (x 1)).card else 0 := by
  simp_rw [weight hF b hb]
  by_cases hx : JInj ![x,b]
  · rw [ite_eq_left hx]
    simp_rw [if_congr (as_completion x b _) rfl rfl, and_iff_right hx]
    exact weighted_count (finTwoArrowEquiv (ZMod p)) _ _
  · simp_rw [if_congr (as_completion x b _) rfl rfl]
    simp [hx]

/-- Reflect all labels and exchange the two outer rows. This preserves each
directed strict-square constraint and identifies the right marginal count. -/
theorem col_weight (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (b : Label p) (hb : (nuOf (primeLaw p (foldGraph (Fin 2)) hF)).weight b ≠ 0)
    (x : Label p) :
    (∑ y, (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) b).weight (y,x)) =
      if JInj ![x,b] then jointMass hF b * (completions (-(b 0)) (-(b 1)) (-(x 0)) (-(x 1))).card
      else 0 := by
  have he (y : Label p) : feasible y b x ↔ JInj ![x,b] ∧
      (-(y 0),-(y 1)) ∈ completions (-(b 0)) (-(b 1)) (-(x 0)) (-(x 1)) := by
    rw [reflected, as_completion]
    rw [valid_neg]
    rfl
  simp_rw [weight hF b hb, if_congr (he _) rfl rfl]
  by_cases hx : JInj ![x,b]
  · rw [ite_eq_left hx]
    simp_rw [and_iff_right hx]
    exact weighted_count ((Equiv.neg (Label p)).trans (finTwoArrowEquiv (ZMod p))) _ _
  · simp [hx]

end Sarkozy.RecordInduction.MiddleRow.FoldTwo
