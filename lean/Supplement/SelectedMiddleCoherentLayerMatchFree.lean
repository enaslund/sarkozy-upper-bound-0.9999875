module

public import Supplement.SelectedMiddleCoherentLayerMatchAuxiliary
public import Supplement.SelectedMiddleCoherentLayerMatchFibreArms

/-! A physical edge, a free output trace vertex and a free input trace vertex
give three Paley factors even though the two free transforms share their
auxiliary label. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap
open Sarkozy.SpectralC.TwoLabel (fieldLaw)

variable {p : ℕ} [Fact p.Prime]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def pin (i : I) : Fin 1 ↪ I := ⟨fun _=>i, fun _ _ _=>Subsingleton.elim _ _⟩

theorem one_edge (hp : p≠2) (E : I→J→Bool) (i : I) (j : J) (h : E i j=true) :
    Bound (cube p I) (cube p J) (graph E) (Real.sqrt p)⁻¹ := by
  simpa only [pow_one] using cube_matching hp E (pin i) (pin j) (fun _=>h)
    (fun a b _=>le_of_eq (Subsingleton.elim a b))

theorem feature_split (i : I) (L : I→Bool) (hi : L i=true) (x : I→ZMod p) (t : ZMod p) :
    rawFeature L x t = rawFeature (fun z : Rest (pin i)=>L z.val) (separate (pin i) x).1 t*
      chi (t-(separate (pin i) x).2 0) := by
  unfold rawFeature
  rw [split_prod (pin i)]
  change _*(∏ a : Fin 1,if L i then chi (t-x i) else 1)=_
  simp only [hi,ite_true,Fin.prod_univ_one]
  rfl

theorem free_bound (hp : p≠2) (E : I→J→Bool) (L : I→Bool) (R : J→Bool)
    (i : I) (j : J) (hi : L i=true) (hj : R j=true) (hrow : ∀ b,E i b=false) (hcol : ∀ a,E a j=false)
    (u : I) (v : J) (hedge : E u v=true) :
    Bound (cube p I) (cube p J) (traced E L R) ((Real.sqrt p)⁻¹^3) := by
  let e := pin i
  let d := pin j
  let E' := fun (a : Rest e) (b : Rest d)=>E a.val b.val
  let u' : Rest e := ⟨u,fun _ eq=>by change i=u at eq;rw [←eq,hrow] at hedge;contradiction⟩
  let v' : Rest d := ⟨v,fun _ eq=>by change j=v at eq;rw [←eq,hcol] at hedge;contradiction⟩
  let L' := fun a : Rest e=>L a.val
  let R' := fun b : Rest d=>R b.val
  let π := fieldLaw p
  let P := fun (x : Fin 1→ZMod p) (t : ZMod p)=>chi (t-x 0)
  let K := fun (x : (Rest e→ZMod p)×(Fin 1→ZMod p)) (y : (Rest d→ZMod p)×(Fin 1→ZMod p))=>
    graph E' x.1 y.1 * ip π (fun t=>rawFeature L' x.1 t*P x.2 t) (fun t=>rawFeature R' y.1 t*P y.2 t)
  have core (x : I→ZMod p) (y : J→ZMod p) : graph E x y = graph E' (separate e x).1 (separate d y).1 := by
    rw [graph_left e,graph_right d]
    have er (b a) : E (e a) b=false := hrow b
    have ec (a : Rest e) (b) : E a.val (d b)=false := hcol a.val
    simp only [graph,er,ec,Bool.false_eq_true,ite_false,prod_const_one,mul_one,E']
  have eq : traced (p:=p) E L R=fun x y=>K (separate e x) (separate d y) := by
    funext x y
    unfold traced
    rw [core]
    have el : rawFeature L x=fun t=>rawFeature L' (separate e x).1 t*P (separate e x).2 t := funext (feature_split i L hi x)
    have er : rawFeature R y=fun t=>rawFeature R' (separate d y).1 t*P (separate d y).2 t := funext (feature_split j R hj y)
    rw [el,er]
  have bound := diagonal_fibres (cube p (Rest e)) (cube p (Rest d)) (cube p (Fin 1)) π (graph E')
    (rawFeature L') (rawFeature R') P (by positivity) (by positivity) (one_edge hp E' u' v' hedge)
    (rawFeature_abs _) (rawFeature_abs _) (single_character_bound hp)
  rw [eq]
  apply bound_reindex (separate e) (separate d) K
  change Bound (FiniteLaw.uniform (_×_)) (FiniteLaw.uniform (_×_)) K _
  rw [←FiniteLaw.uniform_product,←FiniteLaw.uniform_product]
  convert bound using 1;ring

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
