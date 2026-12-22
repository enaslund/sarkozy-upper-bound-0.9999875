module

public import Supplement.PhysicalUpperNine
public import Sarkozy.PartVLaws.Labellable
public import Sarkozy.PartVRecords.DenseComparison

/-! The uncorrected nine-label kernels of §26a on the actual one-layer graph
law. A collision-free common labelling proves their normalizers positive. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings
abbrev st (k : Fin 3) := state k.castSucc
abbrev V (k : Fin 3) (Λ : Type) := (st k).1.field.Obj × (st k).2.field.Obj × Λ
abbrev G (k : Fin 3) (Λ : Type) [Fintype Λ] := fieldGraph (st k).1.field (st k).2.field Λ
abbrev coordsCount (k : Fin 3) := Fintype.card (Obj (st k))
noncomputable abbrev coord (k : Fin 3) := (Fintype.equivFin (Obj (st k))).symm

def position {k : Fin 3} {Λ : Type} (x : V k Λ) : Obj (st k) := (x.1,x.2.1)
def slot {k : Fin 3} {Λ : Type} (a : Obj (st k)) (j : Λ) : V k Λ := (a.1,a.2,j)

def hardEdge (k : Fin 3) (φ : Pat (st k)) (a b : V k (Fin 2)) : Prop :=
  (a.2.2=b.2.2 ∧ (a,b) ∈ (G k (Fin 2)).E) ∨
  (a.2.2=0 ∧ b.2.2=1 ∧ (position a,position b) ∈ queries (st k) φ)

noncomputable def hardGraph (k : Fin 3) (φ : Pat (st k)) : OrientedGraph (V k (Fin 2)) := by
  classical
  refine ⟨univ.filter (fun e => hardEdge k φ e.1 e.2),?_,?_⟩
  · intro a ha
    rcases (mem_filter.mp ha).2 with ⟨_,h⟩|⟨h₀,h₁,_⟩
    · exact (G k (Fin 2)).loopless a h
    · exact Fin.zero_ne_one (h₀.symm.trans h₁)
  · intro a b hab hba
    rcases (mem_filter.mp hab).2 with ⟨he,h⟩|⟨h₀,h₁,_⟩ <;>
      rcases (mem_filter.mp hba).2 with ⟨he',h'⟩|⟨h₀',h₁',_⟩
    · exact (G k (Fin 2)).oriented a b h h'
    · exact Fin.zero_ne_one (h₀'.symm.trans (he.symm.trans h₁'))
    · exact Fin.zero_ne_one (h₀.symm.trans (he'.symm.trans h₁))
    · exact Fin.zero_ne_one (h₀.symm.trans h₁')

theorem hard_mem {k : Fin 3} {φ : Pat (st k)} {a b : V k (Fin 2)} :
    (a,b)∈(hardGraph k φ).E ↔ hardEdge k φ a b := by classical simp [hardGraph]

theorem card_vertices : ∀ k : Fin 3,Fintype.card (V k (Fin 2))=18 := by decide +kernel

def half {k : Fin 3} {F : Type} (y : V k (Fin 2) → F) (l : Fin 2) (v : V k (Fin 1)) :=
  y (v.1,v.2.1,l)

noncomputable def coordinates {k : Fin 3} {F : Type} (x : V k (Fin 1) → F) (i : Fin (coordsCount k)) :=
  x (slot (coord k i) 0)

noncomputable def matrix (k : Fin 3) (φ : Pat (st k)) (i j : Fin (coordsCount k)) : ℝ :=
  (softenedEntry k φ (coord k i) (coord k j) : ℚ)

theorem beta_open : ∀ k : Fin 3, 0 < beta k ∧ beta k < 1 := by decide +kernel

theorem signed_small (k : Fin 3) (φ : Pat (st k)) (a b : Obj (st k))
    (hn : (a,b) ∉ queries (st k) φ) : -1 < softenedEntry k φ a b ∧ softenedEntry k φ a b < 1 := by
  have hb := beta_open k
  simp only [softenedEntry,hn,ite_false,signedEntry]
  split_ifs <;> simp_all <;> linarith

theorem matrix_bounds (k : Fin 3) (φ : Pat (st k)) (i j : Fin (coordsCount k)) :
    -1 ≤ matrix k φ i j ∧ matrix k φ i j ≤ 1 := by
  by_cases h : (coord k i,coord k j) ∈ queries (st k) φ
  · simp [matrix,softenedEntry,h]
  · obtain ⟨a,b⟩ := signed_small k φ _ _ h
    unfold matrix
    exact ⟨by exact_mod_cast a.le,by exact_mod_cast b.le⟩

variable {p : ℕ} [Fact p.Prime]

theorem hard_nonempty (w : Target.Weil) (hp : 2^47≤p) (k : Fin 3) (φ : Pat (st k)) :
    (injLabellings (ZMod p) (hardGraph k φ)).Nonempty := by
  apply injLabellings_nonempty_of_degree (weilBound_of_target w p (by omega)) _ (D:=20)
  · intro v
    exact (card_le_univ _).trans ((card_vertices k).trans_le (by decide))
  · apply threshold_twenty _ (Nat.cast_nonneg _) (card_fieldVertices_le _ _ (by simp))
    rw [ZMod.card]
    exact_mod_cast (le_trans (by decide : 81*10^12≤2^47) hp)

theorem half_feasible {k : Fin 3} {φ : Pat (st k)} {y : V k (Fin 2) → ZMod p}
    (hy : Feasible (ZMod p) (hardGraph k φ) univ y) (l : Fin 2) :
    half y l ∈ injLabellings (ZMod p) (G k (Fin 1)) := by
  rw [mem_injLabellings_iff_feasible]
  constructor
  · rintro ⟨a,b,j⟩ _ ⟨a',b',j'⟩ _ hab
    have he := hy.1 (a,b,l) (mem_univ _) (a',b',l) (mem_univ _) hab
    simpa only [Prod.mk.injEq,and_self,and_true,Subsingleton.elim j j'] using he
  · intro e he _ _
    let u : V k (Fin 2) := (e.1.1,e.1.2.1,l)
    let v : V k (Fin 2) := (e.2.1,e.2.2.1,l)
    have hold := (mem_twoLayerEdges (st k).1.field.rel (st k).2.field.rel e).mp he
    have hu : (u,v) ∈ (G k (Fin 2)).E :=
      (mem_twoLayerEdges (st k).1.field.rel (st k).2.field.rel (u,v)).mpr hold
    exact hy.2 (u,v) (hard_mem.mpr (Or.inl ⟨rfl,hu⟩)) (mem_univ _) (mem_univ _)

theorem strict_mass {k : Fin 3} {φ : Pat (st k)} {y : V k (Fin 2) → ZMod p}
    (hy : Feasible (ZMod p) (hardGraph k φ) univ y) :
    0 < Hdense (matrix k φ) (coordinates (half y 0)) (coordinates (half y 1)) := by
  have dis (i j : Fin (coordsCount k)) : coordinates (half y 0) i ≠ coordinates (half y 1) j := by
    intro eq
    have e := hy.1 (slot (coord k i) 0) (mem_univ _) (slot (coord k j) 1) (mem_univ _) eq
    exact Fin.zero_ne_one (congrArg (fun v : V k (Fin 2) => v.2.2) e)
  rw [Hdense,ite_eq_left dis,one_mul]
  apply prod_pos fun i _ => prod_pos fun j _ => ?_
  let a := coord k i
  let b := coord k j
  let z := coordinates (half y 1) j-coordinates (half y 0) i
  by_cases h : (a,b)∈queries (st k) φ
  · have q := hy.2 (slot a 0,slot b 1) (hard_mem.mpr (Or.inr ⟨rfl,rfl,h⟩)) (mem_univ _) (mem_univ _)
    change 0 < 1+((softenedEntry k φ a b:ℚ):ℝ)*((quadraticChar (ZMod p) z:ℤ):ℝ)
    rw [show quadraticChar (ZMod p) z=1 from q]
    simp [softenedEntry,h]
  · obtain ⟨hl,hu⟩ := signed_small k φ a b h
    have lo : (-1:ℝ) < matrix k φ i j := by unfold matrix; exact_mod_cast hl
    have hi : matrix k φ i j<1 := by unfold matrix; exact_mod_cast hu
    have ne : z≠0 := sub_ne_zero.mpr (Ne.symm (dis i j))
    rcases quadraticChar_dichotomy ne with eq|eq <;>
      change 0 < 1+matrix k φ i j*((quadraticChar (ZMod p) z:ℤ):ℝ) <;> rw [eq] <;> norm_num <;> linarith

noncomputable def normalizer {k : Fin 3} (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k)) :=
  Zdense ((graphLaw _ hn).map coordinates) (matrix k φ)

/-- Positivity on the actual half law for every softened DD, DS and SD pattern. -/
theorem normalizer_pos (w : Target.Weil) (hp : 2^47≤p) {k : Fin 3}
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k)) : 0 < normalizer hn φ := by
  obtain ⟨y,hy⟩ := hard_nonempty w hp k φ
  have hf := (mem_injLabellings_iff_feasible _ _).mp hy
  let M := (graphLaw _ hn).map coordinates
  have hw (l : Fin 2) : 0 < M.weight (coordinates (half y l)) := by
    apply lt_of_lt_of_le _ (le_map_weight (graphLaw _ hn) coordinates (half y l))
    change 0 < (if half y l ∈ injLabellings (ZMod p) (G k (Fin 1)) then 1/(_:ℝ) else 0)
    rw [ite_eq_left (half_feasible hf l)]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hn))
  change 0 < ∑ x, ∑ z, M.weight x*M.weight z*Hdense (matrix k φ) x z
  have nonneg (x z) := mul_nonneg (mul_nonneg (M.nonneg x) (M.nonneg z)) (Hdense_nonneg (matrix_bounds k φ) x z)
  refine sum_pos' (fun x _ => sum_nonneg fun z _ => nonneg x z) ⟨coordinates (half y 0),mem_univ _,?_⟩
  exact sum_pos' (fun z _ => nonneg _ z) ⟨coordinates (half y 1),mem_univ _,mul_pos (mul_pos (hw 0) (hw 1)) (strict_mass hf)⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft
