module

public import Supplement.SelectedUpperRowLayerCycleSupport

/-! For each coordinate opposite a valid cycle triple, the four fixed
neighbour labels are distinct. Weil's graded extension estimate gives at
least p/20 choices, uniformly in that triple and the six middle labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

instance (b : Y p) (t : Fin 2) (j : Fin 3) (u : ZMod p) : Decidable (Site b t j u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def options (b : Y p) (t : Fin 2) (x : T p) (j : Fin 3) : Finset (ZMod p) :=
  univ.filter fun u=>Site b t j u ∧ (∀ i,x i≠u) ∧ edge (x (prev j)) u ∧ edge u (x (next j))

theorem options_iff (b : Y p) (t : Fin 2) (x y : T p) (hx : Row b t x) :
    Part b t x y ↔ ∀ j,y j∈options b t x j := by
  have pn := (by decide : ∀ j,prev (next j)=j ∧ next (prev j)=j)
  constructor
  · rintro ⟨_,Y,D,L⟩ j
    exact mem_filter.mpr ⟨mem_univ _,Y j,fun i=>D i j,(by simpa only [(pn j).2] using (L (prev j)).1),(L j).2⟩
  · intro h
    have H (j) := (mem_filter.mp (h j)).2
    exact ⟨hx,fun j=>(H j).1,fun i j=>(H j).2.1 i,fun j=>⟨by simpa only [(pn j).1] using (H (next j)).2.2.1,(H j).2.2.2⟩⟩

theorem options_card (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun i : Fin 2×Fin 3=>b i.1 i.2)) (t : Fin 2) (x : T p) (hx : Row b t x) (j : Fin 3) :
    (p:ℝ)/20 ≤ (options b t x j).card := by
  let a := prev j
  let d := next j
  let roots : Fin 4→ZMod p := ![b t a,b t d,x a,x d]
  let s : Fin 4→ℤ := ![1,-1,1,-1]
  let L := M b ∪ univ.image x
  have ad : a≠d := (by decide : ∀ i:Fin 3,prev i≠next i) j
  have pair : b t a≠b t d := fun e=>ad (congrArg Prod.snd (@hb (t,a) (t,d) e))
  have out (i k : Fin 3) : x i≠b t k := fun e=>(hx i).1 (e ▸ mem_image_of_mem _ (mem_univ (t,k)))
  have xx : x a≠x d := fun e=>ad (row_injective h3 hx e)
  have hinj : Function.Injective roots := by
    intro i k eq
    fin_cases i <;> fin_cases k <;> first | rfl | exact (pair eq).elim | exact (pair eq.symm).elim | exact (xx eq).elim | exact (xx eq.symm).elim | exact (out _ _ eq).elim | exact (out _ _ eq.symm).elim
  have bl (i) : b t i ∈ L := mem_union_left _ (mem_image_of_mem _ (mem_univ (t,i)))
  have xl (i) : x i ∈ L := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have ub : (M b).card≤6 := card_image_le.trans (by decide : (univ : Finset (Fin 2×Fin 3)).card≤6)
  have ux : (univ.image x).card≤3 := card_image_le.trans (by decide : (univ : Finset (Fin 3)).card≤3)
  have l9 : (L.card:ℝ)≤9 := by exact_mod_cast ((card_union_le ..).trans (Nat.add_le_add ub ux))
  have W4 := (extension_bounds W roots hinj s (fun i=>by fin_cases i <;> decide)
    L (fun i=>by fin_cases i <;> first | exact bl _ | exact xl _)).2
  norm_num [gradedA,gradedB,ZMod.card] at W4
  have inclus : admissible roots s L ⊆ options b t x j := by
    intro u hu
    simp only [admissible,mem_filter,mem_univ,true_and] at hu
    obtain ⟨N,E⟩ := hu
    have nM : u∉M b := fun m=>N (mem_union_left _ m)
    have nx (i) : x i≠u := fun e=>N (e ▸ xl i)
    have fwd (k : ZMod p) (q : quadraticChar (ZMod p) (u-k)= -1) : edge u k := by
      have r := ReservedFold.chi_rev h3 k u
      change quadraticChar (ZMod p) (k-u)=1;omega
    exact mem_filter.mpr ⟨mem_univ _,⟨nM,E 0,fwd _ (E 1)⟩,nx,E 2,fwd _ (E 3)⟩
  have C : ((admissible roots s L).card:ℝ)≤(options b t x j).card := by exact_mod_cast card_le_card inclus
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have root := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)
  have cheap : 0≤(√(p:ℝ)-100)^2 := sq_nonneg _
  nlinarith only [cheap,root,l9,C,W4,big]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
