module

public import Supplement.SelectedUpperRowLayerCycles

/-! The two pinned three-cycles have a rectangular completion condition
at any fixed left triple. Within one cycle the three coordinate supports
are pairwise disjoint in the class-three primes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.Labellings Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]
def M (b : Y p) := univ.image (fun i : Fin 2×Fin 3=>b i.1 i.2)
def prev (j : Fin 3) := j+2
def next (j : Fin 3) := j+1
private theorem pn : ∀ j,prev (next j)=j ∧ next (prev j)=j ∧ prev j≠next j := by decide
def edge (a c : ZMod p) := quadraticChar (ZMod p) (c-a)=1
instance (a c : ZMod p) : Decidable (edge a c) := inferInstanceAs (Decidable (_=1))
def Site (b : Y p) (t : Fin 2) (j : Fin 3) (u : ZMod p) : Prop :=
  u∉M b ∧ edge (b t (prev j)) u ∧ edge u (b t (next j))
def Row (b : Y p) (t : Fin 2) (x : T p) := ∀ j,Site b t j (x j)
def Void (x y : T p) := ∀ i j,x i≠y j
def Link (x y : T p) := ∀ i,edge (x i) (y (next i)) ∧ edge (y i) (x (next i))
def Part (b : Y p) (t : Fin 2) (x y : T p) :=
  Row b t x ∧ Row b t y ∧ Void x y ∧ Link x y
def Across (x : Y p) := Void (x 0) (x 1)
def Mixed (x y : Y p) := Void (x 0) (y 1) ∧ Void (x 1) (y 0)

private theorem reverse {a c : ZMod p} (h3 : p%4=3) (h : edge a c) : ¬edge c a := by
  intro e
  have r := ReservedFold.chi_rev h3 c a
  change quadraticChar (ZMod p) (c-a)=1 at h
  change quadraticChar (ZMod p) (a-c)=1 at e
  omega

theorem site_disjoint (h3 : p%4=3) {b : Y p} {t : Fin 2} {i j : Fin 3} (h : i≠j) {u : ZMod p}
    (H : Site b t i u) : ¬ Site b t j u := by
  intro K
  have geom := (by decide : ∀ i j : Fin 3,i≠j → prev i=next j ∨ next i=prev j) i j h
  rcases geom with e|e
  · exact reverse h3 (e ▸ H.2.1) K.2.2
  · exact reverse h3 (e ▸ H.2.2) K.2.1

theorem row_injective (h3 : p%4=3) {b : Y p} {t : Fin 2} {x : T p} (hx : Row b t x) : Function.Injective x := by
  intro i j eq; by_contra n; exact site_disjoint h3 n (eq ▸ hx i) (hx j)

theorem part_swap {b : Y p} {t : Fin 2} {x y : T p} : Part b t x y ↔ Part b t y x := by
  constructor <;> rintro ⟨X,Y,D,L⟩ <;> exact ⟨Y,X,(fun i j e=>D j i e.symm),(fun i=>(L i).symm)⟩

omit [Fact p.Prime] in
private theorem avoid (b : Y p) {u : ZMod p} (h : u∉M b) (t j) : u≠b t j :=
  fun eq=>h (eq ▸ mem_image_of_mem _ (mem_univ (t,j)))

theorem split (h3 : p%4=3) (b x y : Y p) (hb : Function.Injective (fun i : Fin 2×Fin 3=>b i.1 i.2)) :
    Admissible b x y ↔ (∀ t,Part b t (x t) (y t)) ∧ Across x ∧ Across y ∧ Mixed x y := by
  let z : Fin 3→Y p := ![x,b,y]
  change (Function.Injective (fun v : Fin 3×Fin 2×Fin 3=>z v.1 v.2.1 v.2.2) ∧
    ∀ a d : Fin 3,a≠d → ∀ t j,edge (z a t j) (z d t (next j))) ↔ _
  constructor
  · rintro ⟨I,L⟩
    have ne (a d : Fin 3) (t u : Fin 2) (h : a≠d ∨ t≠u) (j k : Fin 3) : z a t j≠z d u k := by
      intro eq; have v := @I (a,t,j) (d,u,k) eq
      rcases h with n|n
      · exact n (congrArg Prod.fst v)
      · exact n (congrArg (fun q : Fin 3×Fin 2×Fin 3=>q.2.1) v)
    have row (a : Fin 3) (ha : a≠1) (t : Fin 2) : Row b t (z a t) := by
      intro j
      refine ⟨?_,?_,L a 1 ha t j⟩
      · rintro h; obtain ⟨⟨u,k⟩,_,e⟩ := mem_image.mp h
        exact ne a 1 t u (Or.inl ha) j k e.symm
      · simpa only [z,Matrix.cons_val_one,Matrix.cons_val_zero,(pn j).2.1] using L 1 a ha.symm t (prev j)
    exact ⟨fun t=>⟨row 0 (by decide) t,row 2 (by decide) t,ne 0 2 t t (Or.inl (by decide)),
        fun j=>⟨L 0 2 (by decide) t j,L 2 0 (by decide) t j⟩⟩,
      ne 0 0 0 1 (Or.inr (by decide)),ne 2 2 0 1 (Or.inr (by decide)),
      ne 0 2 0 1 (Or.inl (by decide)),ne 0 2 1 0 (Or.inl (by decide))⟩
  · rintro ⟨H,A,B,AB⟩
    have injA (a : Y p) (h : Across a) (row : ∀ t,Function.Injective (a t)) :
        Function.Injective (fun v : Fin 2×Fin 3=>a v.1 v.2) := by
      rintro ⟨t,j⟩ ⟨u,k⟩ e
      fin_cases t <;> fin_cases u <;> first | exact Prod.ext rfl (row _ e) | exact (h _ _ e).elim | exact (h _ _ e.symm).elim
    have away (t u : Fin 2) : Void (x t) (y u) := by
      fin_cases t <;> fin_cases u <;> first | exact (H _).2.2.1 | exact AB.1 | exact AB.2
    constructor
    · rintro ⟨a,i⟩ ⟨d,j⟩ e
      have ax := injA x A (fun t=>row_injective h3 (H t).1)
      have ay := injA y B (fun t=>row_injective h3 (H t).2.1)
      have ex (u v : Fin 2×Fin 3) := avoid b ((H u.1).1 u.2).1 v.1 v.2
      have ey (u v : Fin 2×Fin 3) := avoid b ((H u.1).2.1 u.2).1 v.1 v.2
      fin_cases a <;> fin_cases d <;> first | exact Prod.ext rfl (ax e) | exact Prod.ext rfl (hb e) | exact Prod.ext rfl (ay e) | exact (ex i j e).elim | exact (ex j i e.symm).elim | exact (ey i j e).elim | exact (ey j i e.symm).elim | exact (away i.1 j.1 i.2 j.2 e).elim | exact (away j.1 i.1 j.2 i.2 e.symm).elim
    · intro a d ne t j
      have xy := (H t).2.2.2 j
      have rx := (H t).1
      have ry := (H t).2.1
      have pre (q : T p) (h : Row b t q) : edge (b t j) (q (next j)) := by simpa only [(pn j).1] using (h (next j)).2.1
      fin_cases a <;> fin_cases d <;> first | exact (ne rfl).elim | exact (rx j).2.2 | exact (ry j).2.2 | exact pre _ rx | exact pre _ ry | exact xy.1 | exact xy.2

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
