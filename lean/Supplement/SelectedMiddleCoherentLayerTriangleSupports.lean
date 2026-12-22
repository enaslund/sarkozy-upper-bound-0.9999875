module

public import Supplement.SelectedMiddleCoherentLayerTriangles
public import Supplement.SelectedMiddleCoherentLayerDiagonalGeometry
public import Sarkozy.PositiveRoots.CoherentOffdiagTrace

/-! Projection of each physical support to the four component triangles and
factorization of a single auxiliary evaluation on the actual glued labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.L20Cap Sarkozy.PartV Sarkozy.BlockAdapter
open Sarkozy.PartV.CoherentDictionary

def fullVertex (l b : Bool) (j : Fin 3) : Vertex := ((triBase b j).val,if l then 0 else 1)

def slice (l b : Bool) (S : Support) : Finset (Fin 3) := univ.filter fun j => fullVertex l b j ∈ S

private def idx (w : Bool × Bool × Fin 3) := fullVertex w.1 w.2.1 w.2.2
private noncomputable def eFull : (Bool × Bool × Fin 3) ≃ Vertex :=
  Equiv.ofBijective idx (by decide +kernel)

theorem slice_pairs : ∀ sc ∈ dictionary39, ∀ tc ∈ dictionary39, ∃ b : Bool,
    GoodPair (slice true b sc.1) (slice true b tc.1) ∧
      GoodPair (slice false (!b) sc.1) (slice false (!b) tc.1) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem crossed_slices : (∀ sc ∈ layerCrossedTraces, ∃ b : Bool,
    (slice true b sc.1).Nonempty ∧ (slice false (!b) sc.1).Nonempty) ∧
    (layerCrossedTraces.map (fun sc=>|sc.2|)).sum=22/5 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem glue_triangle (l b : Bool) (j : Fin 3) (x y : L21.Half → ZMod p) :
    L21.cut.glue x y (fullVertex l b j) = if l then restrictTriangle b x j else restrictTriangle b y j := by
  cases l with
  | false =>
    have eq : fullVertex false b j=L21.cut.cut.flip (triVertex b j).val := by cases b <;> fin_cases j <;> rfl
    rw [eq]
    exact Cx.glue_flip L21.cut x y (triVertex b j)
  | true => exact Cx.glue_half L21.cut x y (triVertex b j).property

omit [Fact p.Prime] in
theorem glue_injective_of_disjoint (x y : L21.Half → ZMod p) (hx : Function.Injective x) (hy : Function.Injective y)
    (dis : Disjoint (univ.image x) (univ.image y)) : Function.Injective (L21.cut.glue x y) := by
  have apart (i j : L21.Half) : x i≠y j := fun h =>
    disjoint_left.mp dis (mem_image_of_mem x (mem_univ i)) (h ▸ mem_image_of_mem y (mem_univ j))
  have recover (l b c : Bool) (i j : Fin 3) (h : triVertex b i=triVertex c j) :
      fullVertex l b i=fullVertex l c j :=
    congrArg (fun v : L21.Half => (v.val.1, if l then (0:Fin 2) else 1)) h
  intro v u he
  obtain ⟨⟨l,b,i⟩,rfl⟩ := eFull.surjective v
  obtain ⟨⟨k,c,j⟩,rfl⟩ := eFull.surjective u
  change L21.cut.glue x y (fullVertex l b i)=L21.cut.glue x y (fullVertex k c j) at he
  rw [glue_triangle,glue_triangle] at he
  cases l <;> cases k
  · exact recover _ _ _ _ _ (hy he)
  · exact (apart _ _ he.symm).elim
  · exact (apart _ _ he).elim
  · exact recover _ _ _ _ _ (hx he)

noncomputable def sliceFeature (l b : Bool) (S : Support) (x : Triple p) (z : ZMod p) :=
  StarMatrix.psi (slice l b S) z x

private theorem slice_prod (l b : Bool) (S : Support) (x : Triple p) (z : ZMod p) :
    (∏ j,if fullVertex l b j∈S then chi (z-x j) else 1) = sliceFeature l b S x z := by
  rw [←prod_filter]
  rfl

theorem evaluation_triangles (S : Support) (b : Bool) (x y : L21.Half → ZMod p) (z : ZMod p) :
    evaluation S (L21.cut.glue x y) z =
      (sliceFeature true b S (restrictTriangle b x) z * sliceFeature true (!b) S (restrictTriangle (!b) x) z) *
      (sliceFeature false (!b) S (restrictTriangle (!b) y) z * sliceFeature false b S (restrictTriangle b y) z) := by
  have eq : evaluation S (L21.cut.glue x y) z = ∏ v, if v∈S then chi (z-L21.cut.glue x y v) else 1 := by
    rw [←prod_filter];simp [evaluation]
  rw [eq,←eFull.prod_comp]
  change (∏ t : Bool × Bool × Fin 3, if fullVertex t.1 t.2.1 t.2.2∈S then chi (z-L21.cut.glue x y (fullVertex t.1 t.2.1 t.2.2)) else 1)=_
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,glue_triangle,ite_false,ite_true,Bool.false_eq_true,slice_prod]
  cases b <;> simp only [show (!false)=true from rfl,show (!true)=false from rfl] <;> ac_rfl

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
