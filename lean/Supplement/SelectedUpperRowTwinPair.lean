module

public import Supplement.SelectedUpperRowTwinGraph

/-! Exact conditional pair law, including the fixed middle row and the
collisions between all eighteen labelled vertices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV
  Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.Labellings Sarkozy.UpperRecords Sarkozy.ExtractionK Sarkozy.JointRows
open LayerFold (Flat)
open LayerFold.Exterior (Sign)
variable {p : ℕ} [Fact p.Prime]

def Pair (b : Flat p) (s : Sign) (x y : Flat p) := x∈S b ∧ y∈S b ∧ Coll.Compatible s x y
open Classical in
def FlatPair (P : FiniteLaw (Flat p × Flat p)) (b : Flat p) (s : Sign) : Prop :=
  ∃ c : ℝ,0<c ∧ ∀x y,P.weight (x,y)=if Pair b s x y then c else 0

theorem row_mem {b : Flat p} (hb : Function.Injective b) (x : Flat p) :
    x∈S b ↔ Function.Injective x ∧ (∀i j,x i≠b j) ∧ Links pinSign b x := by
  rw [mem_pinLab_iff]
  constructor
  · rintro ⟨inj,out,h⟩
    refine ⟨inj,fun i j e=>out i (e ▸ mem_image_of_mem _ (mem_univ j)),?_⟩
    intro i j u
    have eq : pins b j (b i)=pinSign i j := LayerFold.Exterior.extra_at b hb _ _ _
    simpa only [eq] using h j (b i) (eq ▸ u)
  · rintro ⟨inj,out,h⟩
    refine ⟨inj,?_,?_⟩
    · intro i m
      obtain ⟨j,_,e⟩ := mem_image.mp m
      exact out i j e.symm
    · intro j v nz
      obtain ⟨i,_,rfl⟩ := mem_image.mp (pin_mem b j v nz)
      have eq : pins b j (b i)=pinSign i j := LayerFold.Exterior.extra_at b hb _ _ _
      simpa only [eq] using h i j (eq ▸ nz)

private theorem compatible (s : Sign) (x y : Flat p) :
    Coll.Compatible s x y ↔ (∀i j,x i≠y j) ∧ Links s x y := by
  refine and_congr_right fun _=>⟨fun f i j nz=>f (i,j) (mem_filter.mpr ⟨mem_univ _,nz⟩),
    fun f e h=>f e.1 e.2 (mem_filter.mp h).2⟩

theorem admissible_pair (d : Bool) {b : Flat p} (hb : Function.Injective b) (x y : Flat p) :
    Admissible d b x y ↔ Pair b (matrix d) x y := by
  unfold Pair Admissible
  rw [row_mem hb,row_mem hb,compatible]
  constructor
  · rintro ⟨h,px,py,edge⟩
    refine ⟨⟨fun i j e=>congrArg Prod.snd (@h (0,i) (0,j) e),?_,px⟩,
      ⟨fun i j e=>congrArg Prod.snd (@h (2,i) (2,j) e),?_,py⟩,?_,edge⟩
    · exact fun i j e=>(by decide : (0:Fin 3)≠1) (congrArg Prod.fst (@h (0,i) (1,j) e))
    · exact fun i j e=>(by decide : (2:Fin 3)≠1) (congrArg Prod.fst (@h (2,i) (1,j) e))
    · exact fun i j e=>(by decide : (0:Fin 3)≠2) (congrArg Prod.fst (@h (0,i) (2,j) e))
  · rintro ⟨⟨ix,xb,px⟩,⟨iy,yb,py⟩,xy,edge⟩
    refine ⟨?_,px,py,edge⟩
    rintro ⟨a,i⟩ ⟨d,j⟩ e
    fin_cases a <;> fin_cases d <;>
      first | exact Prod.ext rfl (ix e) | exact Prod.ext rfl (hb e) | exact Prod.ext rfl (iy e) |
        exact (xb i j e).elim | exact (yb i j e).elim | exact (xb j i e.symm).elim |
        exact (yb j i e.symm).elim | exact (xy i j e).elim | exact (xy j i e.symm).elim

noncomputable abbrev E (n : TailNonempty p) := rowLaw2 (tailFieldLaws p n) .E rfl .F
noncomputable abbrev F (n : TailNonempty p) := rowLaw2 (tailFieldLaws p n) .F rfl .F
noncomputable abbrev physicalLaw (n : TailNonempty p) (d : Bool) := if d then F n else E n
theorem graph_nonempty (n : TailNonempty p) (d : Bool) : (injLabellings (ZMod p) (graph d)).Nonempty := by
  cases d
  · exact n.two .E .F
  · exact n.two .F .F
theorem row_eq (n : TailNonempty p) (d : Bool) :
    physicalLaw n d=(graphLaw (graph d) (graph_nonempty n d)).map (rowRead (Equiv.refl _) (cTwo .F)) := by
  cases d
  · exact two0E_eq p n .F
  · exact two0F_eq p n .F

theorem middle_inj (n : TailNonempty p) (b : X p) (he : (nuOf (E n)).weight b≠0) :
    Function.Injective (read p b) := by
  have h := graph_middle_injective (graph false) (graph_nonempty n false) (cTwo .F) b (by rwa [←row_eq])
  exact h.comp (pos.trans (cTwo .F).symm).injective

noncomputable def pair (P : FiniteLaw (Fin 3→X p)) (b : X p) :=
  (condLaw P b).map ((read p).prodCongr (read p))

theorem physical_pair (n : TailNonempty p) (d : Bool) (b : X p)
    (hb : Function.Injective (read p b)) (h : (nuOf (physicalLaw n d)).weight b≠0) :
    FlatPair (pair (physicalLaw n d) b) (read p b) (matrix d) := by
  classical
  let P := physicalLaw n d
  let C := ((injLabellings (ZMod p) (graph d)).card:ℝ)
  have cp : 0<C := by unfold C;exact_mod_cast (graph_nonempty n d).card_pos
  refine ⟨(1/C)/(nuOf P).weight b,div_pos (one_div_pos.mpr cp) (lt_of_le_of_ne ((nuOf P).nonneg _) h.symm),?_⟩
  intro u v
  rw [pair,map_equiv_weight]
  change (condLaw P b).weight ((read p).symm u,(read p).symm v)=_
  let x := (read p).symm u
  let y := (read p).symm v
  have wt : P.weight ![x,b,y]=(graphLaw (graph d) (graph_nonempty n d)).weight ((rowReadEquiv (cTwo .F)).symm ![x,b,y]) :=
    (congrArg (fun ρ : FiniteLaw (Fin 3→X p)=>ρ.weight ![x,b,y]) (row_eq n d)).trans
      (graph_row_weight (graph d) (graph_nonempty n d) (cTwo .F) ![x,b,y])
  rw [condLaw_weight _ h,wt]
  have same := (graph_mem d x b y).trans (admissible_pair d hb (read p x) (read p y))
  rw [show read p x=u from (read p).apply_symm_apply _,show read p y=v from (read p).apply_symm_apply _] at same
  simp only [graphLaw]
  split
  next m => rw [ite_eq_left (same.mp m)]
  next m => rw [ite_eq_right (fun t=>m (same.mpr t)),zero_div]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
