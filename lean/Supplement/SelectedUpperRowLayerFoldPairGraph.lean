module

public import Supplement.SelectedUpperRowLayerFoldRowMass

/-! Exact supports of the physical fold and matching pairs, on the same
strict pin set. Their outer cross matrices differ. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.BlockRows Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.UpperRecords
open LayerCycles (Y M Site Row Void Link prev next edge)
variable {p : ℕ} [Fact p.Prime]

abbrev unc (z : Y p) (i : I) := z i.1 i.2
abbrev S (b : Y p) := pinLab (M b) (pins b)
def matchSign (i j : Fin 6) : ℤ :=
  if (order.symm i).1=(order.symm j).1 then LayerCycles.sign (order.symm i).2 (order.symm j).2 else 0

theorem flat_mem {b : Y p} (hb : Function.Injective (unc b)) (z : Y p) :
    flatten z∈S b ↔ Function.Injective (unc z) ∧ ∀ t, LayerCycles.Row b t (z t) := by
  have H := reindex_mem b hb (unc z)
  change flatten z ∈ S b ↔ unc z ∈ Coll.strictSet (cells b) at H
  rw [H]
  simp only [Coll.strictSet,mem_filter,mem_univ,true_and]
  refine and_congr_right fun _=>⟨fun h t j=>(mem_filter.mp (h (t,j))).2,?_⟩
  exact fun h i=>mem_filter.mpr ⟨mem_univ _,h i.1 i.2⟩

omit [Fact p.Prime] in
private theorem noCross (x y : Y p) :
    (∀ i j : Fin 6,flatten x i≠flatten y j) ↔ ∀ i j : I,unc x i≠unc y j := by
  constructor
  · intro h i j; simpa [flatten,unc] using h (order i) (order j)
  · exact fun h i j=>h (order.symm i) (order.symm j)

private theorem common (b x y : Y p) (hb : Function.Injective (unc b)) :
    (Function.Injective (fun u : Fin 3×I=>(![x,b,y] u.1) u.2.1 u.2.2) ∧
      ∀ t,LayerCycles.Row b t (x t) ∧ LayerCycles.Row b t (y t)) ↔
    flatten x∈S b ∧ flatten y∈S b ∧ ∀ i j : Fin 6,flatten x i≠flatten y j := by
  rw [flat_mem hb,flat_mem hb,noCross]
  let z := fun u : Fin 3×I=>(![x,b,y] u.1) u.2.1 u.2.2
  constructor
  · rintro ⟨inj,rows⟩
    refine ⟨⟨fun i j e=>congrArg Prod.snd (@inj (0,i) (0,j) e),fun t=>(rows t).1⟩,
      ⟨fun i j e=>congrArg Prod.snd (@inj (2,i) (2,j) e),fun t=>(rows t).2⟩,?_⟩
    exact fun i j e=>(by decide : (0:Fin 3)≠2) (congrArg Prod.fst (@inj (0,i) (2,j) e))
  · rintro ⟨⟨ix,rx⟩,⟨iy,ry⟩,away⟩
    have px (i j : I) : unc x i≠unc b j := fun e=>(rx i.1 i.2).1 (show unc _ i∈M b from e.symm ▸ mem_image_of_mem _ (mem_univ j))
    have py (i j : I) : unc y i≠unc b j := fun e=>(ry i.1 i.2).1 (show unc _ i∈M b from e.symm ▸ mem_image_of_mem _ (mem_univ j))
    refine ⟨?_,fun t=>⟨rx t,ry t⟩⟩
    rintro ⟨a,i⟩ ⟨d,j⟩ e
    fin_cases a <;> fin_cases d <;>
      first | exact Prod.ext rfl (ix e) | exact Prod.ext rfl (hb e) | exact Prod.ext rfl (iy e) |
        exact (px i j e).elim | exact (py i j e).elim | exact (px j i e.symm).elim |
        exact (py j i e.symm).elim | exact (away i j e).elim | exact (away j i e.symm).elim

def Pair (b : Y p) (s : Exterior.Sign) (x y : Flat p) : Prop := x∈S b ∧ y∈S b ∧ Coll.Compatible s x y

private theorem fold_edges (x y : Y p) :
    (∀ e∈Coll.pairSet sign,quadraticChar (ZMod p) ((sign e.1 e.2:ZMod p)*(flatten y e.2-flatten x e.1))=1) ↔
      ∀ i j : I,coeff i j=1 → edge (unc x i) (unc y j) := by
  have cs : ∀ i j,coeff i j=0 ∨ coeff i j=1 := by decide +kernel
  constructor
  · intro h i j c
    have eq : sign (order i) (order j)=1 := by simp [sign,c]
    have m : (order i,order j)∈Coll.pairSet sign := mem_filter.mpr ⟨mem_univ _,by rw [eq];decide⟩
    simpa [eq,flatten,edge,unc] using h (order i,order j) m
  · intro h e me
    have eq : coeff (order.symm e.1) (order.symm e.2)=1 := (cs _ _).resolve_left (mem_filter.mp me).2
    have sig : sign e.1 e.2=1 := eq
    simpa [sig,flatten,edge,unc] using h (order.symm e.1) (order.symm e.2) eq

theorem fold_pair (b x y : Y p) (hb : Function.Injective (unc b)) :
    Admissible b x y ↔ Pair b sign (flatten x) (flatten y) := by
  rw [support_iff]
  change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _ ∧ _
  rw [←fold_edges]
  constructor
  · rintro ⟨i,row,links⟩
    obtain ⟨a,c,d⟩ := (common b x y hb).mp ⟨i,row⟩
    exact ⟨a,c,d,links⟩
  · rintro ⟨a,c,d,links⟩
    obtain ⟨i,row⟩ := (common b x y hb).mpr ⟨a,c,d⟩
    exact ⟨i,row,links⟩

private theorem match_edges (x y : Y p) :
    (∀ e∈Coll.pairSet matchSign,quadraticChar (ZMod p) ((matchSign e.1 e.2:ZMod p)*(flatten y e.2-flatten x e.1))=1) ↔
      ∀ t,Link (x t) (y t) := by
  have sig₁ : ∀ (t : Fin 2) (j : Fin 3),matchSign (order (t,j)) (order (t,next j))=1 := by decide +kernel
  have sig₂ : ∀ (t : Fin 2) (j : Fin 3),matchSign (order (t,next j)) (order (t,j))= -1 := by decide +kernel
  have rule : ∀ i j,matchSign i j≠0 →
      ((order.symm j).1=(order.symm i).1 ∧ (order.symm j).2=next (order.symm i).2 ∧ matchSign i j=1) ∨
      ((order.symm i).1=(order.symm j).1 ∧ (order.symm i).2=next (order.symm j).2 ∧ matchSign i j= -1) := by decide +kernel
  have neg (u v : ZMod p) : ((-1:ℤ):ZMod p)*(u-v)=v-u := by push_cast;ring
  constructor
  · intro h t j
    have get (i k : Fin 6) (ne : matchSign i k≠0) := h (i,k) (mem_filter.mpr ⟨mem_univ _,ne⟩)
    have f := get _ _ (show matchSign (order (t,j)) (order (t,next j))≠0 by rw [sig₁];decide)
    have r := get _ _ (show matchSign (order (t,next j)) (order (t,j))≠0 by rw [sig₂];decide)
    rw [sig₁] at f
    rw [sig₂,neg] at r
    simpa only [flatten,Equiv.symm_apply_apply,Int.cast_one,one_mul,edge] using And.intro f r
  · rintro h ⟨i,j⟩ m
    rcases rule i j (mem_filter.mp m).2 with ⟨t,k,s⟩|⟨t,k,s⟩
    · change quadraticChar (ZMod p) ((matchSign i j:ZMod p)*(flatten y j-flatten x i))=1
      rw [s,Int.cast_one,one_mul]
      simpa only [flatten,t,k,edge] using (h (order.symm i).1 (order.symm i).2).1
    · change quadraticChar (ZMod p) ((matchSign i j:ZMod p)*(flatten y j-flatten x i))=1
      rw [s,neg]
      simpa only [flatten,t,k,edge] using (h (order.symm j).1 (order.symm j).2).2

theorem matching_pair (h3 : p%4=3) (b x y : Y p) (hb : Function.Injective (unc b)) :
    LayerCycles.Admissible b x y ↔ Pair b matchSign (flatten x) (flatten y) := by
  change _ ↔ _ ∧ _ ∧ _ ∧ _
  rw [match_edges]
  constructor
  · intro H
    obtain ⟨parts,_,_,_⟩ := (LayerCycles.split h3 b x y hb).mp H
    obtain ⟨a,c,d⟩ := (common b x y hb).mp ⟨H.1,fun t=>⟨(parts t).1,(parts t).2.1⟩⟩
    exact ⟨a,c,d,fun t=>(parts t).2.2.2⟩
  · rintro ⟨a,c,d,links⟩
    obtain ⟨i,row⟩ := (common b x y hb).mpr ⟨a,c,d⟩
    have cross := (noCross x y).mp d
    apply (LayerCycles.split h3 b x y hb).mpr
    refine ⟨fun t=>⟨(row t).1,(row t).2,fun l m=>cross (t,l) (t,m),links t⟩,?_,?_,
      fun l m=>cross (0,l) (1,m),fun l m=>cross (1,l) (0,m)⟩
    · intro l m e; exact (by decide : (0:Fin 2)≠1) (congrArg (fun q : Fin 3×I=>q.2.1) (@i (0,0,l) (0,1,m) e))
    · intro l m e; exact (by decide : (0:Fin 2)≠1) (congrArg (fun q : Fin 3×I=>q.2.1) (@i (2,0,l) (2,1,m) e))

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
