module

public import Supplement.PhysicalUpperMergeOldBlock
public import Supplement.PhysicalUpperMergeLayer

/-! If the separate half permutations preserve the old marginals, the change
of the old pairing costs at most twice its centered covariance price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
open Finset Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.PartVLaws Sarkozy.Labellings

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
variable (hne : UpperNonempty pr) {a b : FType} (D : FieldLaw pr hne a b)
variable (e : Fin 2 → Equiv.Perm (Sites a b))
variable (single : ∀ k,IsAutomorphism (fieldGraph a b (Fin 1)) (onLayers fun _ => e k))
variable (glob : ∀ k,IsAutomorphism (fieldGraph a b (Fin 2)) (onLayers fun _ => e k))

theorem mean_permute (q : Equiv.Perm (Sites a b)) (hq : IsAutomorphism (fieldGraph a b (Fin 2)) (onLayers fun _ => q))
    (f : test pr a b) : mean pr hne (permute pr q f)=mean pr hne f :=
  blockGraphLaw_expect_auto pr _ _ _ hq (fun z => f (layerOf z 0))

include glob in
theorem cost_renamed {r C K : ℝ}
    (price : ∀ f g,|change pr hne D.law f g|≤C*r*norm pr hne f*norm pr hne g)
    (cov : ∀ f g,|eval pr (original pr hne a b) f g-mean pr hne f*mean pr hne g|≤K*r*norm pr hne f*norm pr hne g)
    (f g : test pr a b) :
    |change pr hne (D.renamed pr hne e single).law f g|≤(C+2*K)*r*norm pr hne f*norm pr hne g := by
  let F := permute pr (e 0) f
  let G := permute pr (e 1) g
  let o := original pr hne a b
  let z := mean pr hne f*mean pr hne g
  have first := price F G
  have second := cov F G
  have third := cov f g
  have eq₀ : norm pr hne F=norm pr hne f := norm_permute pr hne _ (glob 0) f
  have eq₁ : norm pr hne G=norm pr hne g := norm_permute pr hne _ (glob 1) g
  rw [eq₀,eq₁] at first second
  rw [show mean pr hne F=mean pr hne f from mean_permute pr hne _ (glob 0) f,
    show mean pr hne G=mean pr hne g from mean_permute pr hne _ (glob 1) g] at second
  have sum := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add first second)) third)
  have eq : change pr hne (D.renamed pr hne e single).law f g =
      (change pr hne D.law F G+(eval pr o F G-z))-(eval pr o f g-z) := by
    change (D.law.map _).expect _-_ = (_-_+(_-_))-(_-_)
    rw [FiniteLaw.expect_map]
    change eval pr D.law F G-eval pr o f g=_
    ring
  exact eq ▸ sum.trans_eq (by ring)

noncomputable def originalField (a b : FType) : FieldLaw pr hne a b where
  law := original pr hne a b
  support := upper_layersSupported pr hne a b
  translate c y := by
    change (FiniteLaw.tensor _).weight _=(FiniteLaw.tensor _).weight _
    rw [tensor_weight,tensor_weight]
    exact prod_congr rfl fun i _ => graphLaw_weight_translate _ _ (c i) (fun v => y v i)

theorem old_query {u v : Vertices a b (Fin 2)} (edge : twoLayerEdge a.rel b.rel u v=true)
    (y : Vertices a b (Fin 2) → BlockLabel pr) (hy : (originalField pr hne a b).law.weight y≠0) (i : ι) :
    quadraticChar (ZMod (pr i)) (y v i-y u i)=1 := by
  have feas := (mem_injLabellings_iff_feasible _ _).mp (blockGraphLaw_support pr _ _ hy i)
  exact feas.2 (u,v) ((mem_twoLayerGraph ..).mpr edge) (mem_univ _) (mem_univ _)

end Sarkozy.RecordInduction.UpperRepair.Rename
