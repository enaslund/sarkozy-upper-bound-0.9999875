module

public import Supplement.MiddleRowMatching
public import Sarkozy.UpperReference.UpperStars

/-! The support and marginal degrees of the actual one-layer folded prime law. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow.FoldOne

open Finset Sarkozy.Labellings Sarkozy.FiveType Sarkozy.PartV Sarkozy.BlockRows
  Sarkozy.TailCorr

abbrev Label (p : ℕ) := Fin 1 → ZMod p

variable {p : ℕ} [Fact p.Prime]

def arc (x y : Label p) : Prop := quadraticChar (ZMod p) (y 0 - x 0) = 1

instance (x y : Label p) : Decidable (arc x y) := inferInstanceAs (Decidable (quadraticChar (ZMod p) (y 0 - x 0) = 1))

noncomputable def row (b x : Label p) : Finset (Label p) := (univ.filter (arc x)).erase b

noncomputable def col (b y : Label p) : Finset (Label p) :=
  (univ.filter (fun x => arc x y)).erase b

private theorem arc_ne {x y : Label p} (h : arc x y) : x ≠ y := by
  rintro rfl
  simp [arc] at h

omit [Fact p.Prime] in
private theorem same_value {x y : Label p} (h : x 0 = y 0) : x = y := by
  funext i
  exact Subsingleton.elim i 0 ▸ h

private theorem fold_support (x b y : Label p) :
    (fun z : Fin 3 × Fin 1 => ![x,b,y] z.1 z.2) ∈ injLabellings (ZMod p) (foldGraph (Fin 1)) ↔
      x ≠ b ∧ y ≠ b ∧ arc x y := by
  rw [mem_injLabellings_iff_feasible]
  constructor
  · intro h
    have hi : JInj ![x,b,y] := fun a c e => h.1 a (mem_univ _) c (mem_univ _) e
    have hxb : x ≠ b := by
      intro e
      have h' := hi (a₁ := (0,0)) (a₂ := (1,0)) (congrFun e 0)
      exact (by decide : ((0,0) : Fin 3 × Fin 1) ≠ (1,0)) h'
    have hyb : y ≠ b := by
      intro e
      have h' := hi (a₁ := (2,0)) (a₂ := (1,0)) (congrFun e 0)
      exact (by decide : ((2,0) : Fin 3 × Fin 1) ≠ (1,0)) h'
    exact ⟨hxb, hyb, h.2 ((0,0),(2,0)) ((mem_foldGraph _ _).mpr ⟨rfl,rfl⟩)
      (mem_univ _) (mem_univ _)⟩
  · rintro ⟨hxb,hyb,hxy⟩
    have hxv : x 0 ≠ b 0 := fun h => hxb (same_value h)
    have hyv : y 0 ≠ b 0 := fun h => hyb (same_value h)
    have hxyv : x 0 ≠ y 0 := fun h => arc_ne hxy (same_value h)
    constructor
    · rintro ⟨a,i⟩ _ ⟨c,j⟩ _ e
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      fin_cases a <;> fin_cases c <;>
        simp_all [Ne.symm hxv, Ne.symm hyv, Ne.symm hxyv]
    · rintro ⟨⟨a,i⟩,c,j⟩ h _ _
      obtain ⟨rfl,rfl⟩ := (mem_foldGraph _ _).mp h
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact hxy

noncomputable def jointMass (hF : (injLabellings (ZMod p) (foldGraph (Fin 1))).Nonempty)
    (b : Label p) : ℝ := (1 / ((injLabellings (ZMod p) (foldGraph (Fin 1))).card : ℝ)) /
      (nuOf (primeLaw p (foldGraph (Fin 1)) hF)).weight b

theorem jointMass_pos (hF : (injLabellings (ZMod p) (foldGraph (Fin 1))).Nonempty)
    (b : Label p) (hb : (nuOf (primeLaw p (foldGraph (Fin 1)) hF)).weight b ≠ 0) :
    0 < jointMass hF b := by
  have hn : 0 < ((injLabellings (ZMod p) (foldGraph (Fin 1))).card : ℝ) := by exact_mod_cast hF.card_pos
  have hm := lt_of_le_of_ne ((nuOf (primeLaw p (foldGraph (Fin 1)) hF)).nonneg b) hb.symm
  unfold jointMass
  positivity

theorem conditional_weight (hF : (injLabellings (ZMod p) (foldGraph (Fin 1))).Nonempty)
    (b : Label p) (hb : (nuOf (primeLaw p (foldGraph (Fin 1)) hF)).weight b ≠ 0)
    (x y : Label p) :
    (BlockRows.condLaw (primeLaw p (foldGraph (Fin 1)) hF) b).weight (x,y) =
      if x ≠ b ∧ y ≠ b ∧ arc x y then jointMass hF b else 0 := by
  rw [BlockRows.condLaw_weight _ hb, objLaw_weight]
  change (if (fun z : Fin 3 × Fin 1 => ![x,b,y] z.1 z.2) ∈
    injLabellings (ZMod p) (foldGraph (Fin 1)) then _ else _) / _ = _
  rw [if_congr (fold_support x b y) rfl rfl]
  split_ifs <;> simp [jointMass]

private theorem card_translate (hp : 3 < p) (e : Label p ≃ ZMod p) :
    ((univ.filter fun y : Label p => quadraticChar (ZMod p) (e y) = 1).card : ℝ) =
      ((p:ℝ)-1)/2 := by
  have hc : (univ.filter fun y : Label p => quadraticChar (ZMod p) (e y) = 1).card =
      (univ.filter fun z : ZMod p => quadraticChar (ZMod p) z = 1).card := by
    apply card_bij (fun y _ => e y)
    · intro y hy; simpa using hy
    · intro y _ z _ h; exact e.injective h
    · intro z hz; exact ⟨e.symm z, by simpa using hz, e.apply_symm_apply z⟩
  rw [hc]
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  simpa [ZMod.card] using Sarkozy.UpperReference.UpperStars.card_squares (F := ZMod p) hchar

omit [Fact p.Prime] in
private theorem erased_degree (A : Finset (Label p)) (b : Label p)
    (hA : (A.card:ℝ) = ((p:ℝ)-1)/2) :
    ((p:ℝ)-3)/2 ≤ ((A.erase b).card:ℝ) ∧ ((A.erase b).card:ℝ) ≤ ((p:ℝ)-1)/2 := by
  by_cases h : b ∈ A
  · have hc : (A.erase b).card + 1 = A.card := card_erase_add_one h
    have hc' : ((A.erase b).card:ℝ) + 1 = (A.card:ℝ) := by exact_mod_cast hc
    constructor <;> linarith
  · rw [erase_eq_of_notMem h, hA]
    constructor <;> linarith

theorem row_degree (hp : 3 < p) (b x : Label p) :
    ((p:ℝ)-3)/2 ≤ ((row b x).card:ℝ) ∧ ((row b x).card:ℝ) ≤ ((p:ℝ)-1)/2 := by
  apply erased_degree
  let e := (Equiv.funUnique (Fin 1) (ZMod p)).trans (Equiv.subRight (x 0))
  rw [← card_translate hp e]
  congr 2

theorem col_degree (hp : 3 < p) (b y : Label p) :
    ((p:ℝ)-3)/2 ≤ ((col b y).card:ℝ) ∧ ((col b y).card:ℝ) ≤ ((p:ℝ)-1)/2 := by
  apply erased_degree
  let e := (Equiv.funUnique (Fin 1) (ZMod p)).trans (Equiv.subLeft (y 0))
  rw [← card_translate hp e]
  congr 2

end Sarkozy.RecordInduction.MiddleRow.FoldOne
