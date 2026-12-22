module

public import Supplement.SelectedMiddleCoherentLayerCollisionChart
public import Sarkozy.Functional.SignedIndex
public import Sarkozy.PositiveRoots.RootMass

/-! Exact factorization of the twelve physical soft factors into the even and
odd triangle factors. The odd order is reversed so the two factors coincide. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.L20Cap Sarkozy.PartV Sarkozy.BlockAdapter

def triBase (odd : Bool) : Fin 3 → Fin 6 :=
  if odd then ![1,5,3] else ![0,2,4]
def before : Fin 3 → Fin 3 := ![2,0,1]
def after : Fin 3 → Fin 3 := ![1,2,0]

noncomputable def triVertex (b : Bool) (i : Fin 3) : L21.Half := L21.v (triBase b i)
theorem tri_vertices : Function.Bijective (fun i : Bool × Fin 3 => triVertex i.1 i.2) := by decide +kernel

private noncomputable def triEdge (t : Bool × Fin 3 × Bool) : L21.Edge :=
  (triVertex t.1 ((if t.2.2 then before else after) t.2.1),triVertex t.1 t.2.1)
private theorem tri_edges : L21.cut.crossPairs=univ.image triEdge := by decide +kernel
private theorem tri_edge_inj : Function.Injective triEdge := by decide +kernel
private theorem tri_sign : ∀ t : Bool × Fin 3 × Bool,
    L21.cut.sgn (triEdge t).1 (triEdge t).2=if t.2.2 then 1 else -1 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]
abbrev Triple (p : ℕ) := Fin 3 → ZMod p

noncomputable def restrictTriangle (b : Bool) (x : L21.Half → ZMod p) : Triple p :=
  fun i => x (triVertex b i)

noncomputable def triangleColumn (x : Triple p) (j : Fin 3) (v : ZMod p) : ℝ :=
  (1+chi (v-x (before j)))*(1+chi (x (after j)-v))

noncomputable def triangleKernel (x y : Triple p) : ℝ := ∏ j, triangleColumn x j (y j)

omit [Fact p.Prime] in
theorem restrictTriangle_inj (b : Bool) (x : L21.Half → ZMod p) (hx : Function.Injective x) :
    Function.Injective (restrictTriangle b x) := by
  intro i j e
  have h := tri_vertices.1 (a₁ := (b,i)) (a₂ := (b,j)) (hx e)
  exact congrArg Prod.snd h

theorem triangle_product (x y : L21.Half → ZMod p) :
    Cx.prodKer L21.cut x y =
      triangleKernel (restrictTriangle false x) (restrictTriangle false y) *
      triangleKernel (restrictTriangle true x) (restrictTriangle true y) := by
  classical
  unfold Cx.prodKer
  rw [tri_edges,prod_image (fun _ _ _ _ h => tri_edge_inj h)]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,triangleKernel]
  conv_rhs => rw [mul_comm]
  congr 1
  all_goals
    apply prod_congr rfl
    intro j _
    simp only [Spectral.sgnF,tri_sign, Bool.false_eq_true,ite_false,ite_true,
      Int.cast_neg,Int.cast_one,neg_one_mul,one_mul]
    simp [triangleColumn,restrictTriangle,triEdge,chi]
    left; congr 1; abel

theorem triangle_symmetric (x y : Triple p) : triangleKernel x y=triangleKernel y x := by
  simp [triangleKernel,triangleColumn,before,after,Fin.prod_univ_succ]
  ring

theorem triangle_column_range (x : Triple p) (j : Fin 3) (v : ZMod p) :
    0≤triangleColumn x j v ∧ triangleColumn x j v≤4 := by
  let a := Sarkozy.Extraction.coverRow_one_add_chi (v-x (before j))
  let b := Sarkozy.Extraction.coverRow_one_add_chi (x (after j)-v)
  exact ⟨mul_nonneg a.1 b.1,(mul_le_mul a.2 b.2 b.1 (by norm_num)).trans_eq (by norm_num)⟩

theorem triangle_range (x y : Triple p) : 0≤triangleKernel x y ∧ triangleKernel x y≤64 := by
  constructor
  · exact prod_nonneg fun j _ => (triangle_column_range x j _).1
  · calc _ ≤ ∏ _j : Fin 3, (4:ℝ) := prod_le_prod₀ (fun j _ => (triangle_column_range x j _).1) (fun j _ => (triangle_column_range x j _).2)
         _ = _ := by norm_num

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
