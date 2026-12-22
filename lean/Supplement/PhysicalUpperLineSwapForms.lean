module

public import Supplement.PhysicalUpperLineSwapGeometry

/-! The accepting LR/RL law is symmetric on the complete block. Its change
reduces exactly to the old pairing on the involution-odd parts of both tests. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineSwap
open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison Rename
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
    (hn : UpperNonempty pr) {s : Bool} (φ : pattern (state s))
set_option quotPrecheck false
local notation "P" => original pr hn (state s).1.field (state s).2.field
local notation "T" => test pr (state s).1.field (state s).2.field
local notation "U" => permute pr (swapSite s)

theorem eval_old_symmetric (f g : T) : eval pr P f g=eval pr P g f := by
  have h := blockGraphLaw_expect_auto pr _ (hn.two (state s).1.field (state s).2.field) (upLayerSwap _ _)
    (upLayerSwap_automorphism _ _) (fun y => f (layerOf y 0)*g (layerOf y 1))
  exact h.symm.trans (FiniteLaw.expect_congr _ (fun y => mul_comm _ _))

theorem eval_both (f g : T) : eval pr P (U f) (U g)=eval pr P f g := by
  have a := simultaneous (L:=Fin 2) s 1
  simp only [halfMap,show (1 : Fin 2)≠0 by decide,ite_false] at a
  exact blockGraphLaw_expect_auto pr _ _ _ a (fun y => f (layerOf y 0)*g (layerOf y 1))

omit [Fintype ι] [DecidableEq ι] [∀ i,Fact (pr i).Prime] in
theorem permute_twice (f : T) : U (U f)=f := by
  funext z
  change f _=f z
  apply congrArg f
  funext v
  exact congrArg z (swap_twice s v)

theorem eval_move (f g : T) : eval pr P (U f) g=eval pr P f (U g) := by
  have h := eval_both pr hn f (U g)
  rwa [permute_twice] at h

theorem eval_new (f g : T) : eval pr (layer pr hn φ).law f g=eval pr P f (U g) := by
  change ((P).map _).expect _=_
  rw [FiniteLaw.expect_map]
  rfl

theorem change_symmetric (f g : T) : change pr hn (layer pr hn φ).law f g=change pr hn (layer pr hn φ).law g f := by
  simp only [change,eval_new]
  exact congrArg₂ (·-·) ((eval_old_symmetric pr hn f (U g)).trans (eval_move pr hn g f)) (eval_old_symmetric pr hn f g)

/-- Using the unscaled differences keeps the identity valid on singular marginals. -/
def difference (f : T) : T := fun z => f z-U f z

theorem change_difference (f g : T) :
    change pr hn (layer pr hn φ).law f g= -(eval pr P (difference pr f) (difference pr g))/2 := by
  have e : eval pr P (difference pr f) (difference pr g)=
      eval pr P f g-eval pr P f (U g)-eval pr P (U f) g+eval pr P (U f) (U g) := by
    unfold eval
    simp only [←FiniteLaw.expect_sub,←FiniteLaw.expect_add]
    apply FiniteLaw.expect_congr
    intro z
    unfold difference
    ring
  rw [e,eval_move,eval_both,change,eval_new]
  ring

theorem observed_symmetric (f g : halfTest pr) :
    observedForm pr hn φ (layer pr hn φ).law f g=observedForm pr hn φ (layer pr hn φ).law g f := by
  exact (old_change pr hn _ _ (layer pr hn φ).support _ _).symm.trans
    ((change_symmetric pr hn φ (pullTest pr φ f) (pullTest pr φ g)).trans
    (old_change pr hn _ _ (layer pr hn φ).support _ _))

theorem observed_difference (f g : halfTest pr) :
    observedForm pr hn φ (layer pr hn φ).law f g=
      -(eval pr P (difference pr (pullTest pr φ f)) (difference pr (pullTest pr φ g)))/2 :=
  (old_change pr hn _ _ (layer pr hn φ).support _ _).symm.trans (change_difference pr hn φ _ _)

end Sarkozy.RecordInduction.UpperRepair.LineSwap
