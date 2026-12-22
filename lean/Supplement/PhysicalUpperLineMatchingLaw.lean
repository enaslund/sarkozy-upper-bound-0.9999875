module

public import Supplement.PhysicalUpperLineMatchingLift
public import Supplement.PhysicalUpperLineMatchingBlock

/-! Reassemble complete CL field laws. The first layer comes from the
first original, and the second from an independent original conditioned
by the corrected weight on the two observed tuples. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.F7Repair
open Sarkozy.NormBoundsPaper
variable {p : ℕ} [Fact p.Prime] (hn : (injLabellings (ZMod p) G).Nonempty)
variable (φ : pattern state) (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
local notation "M" => graphLaw G hn
local notation "F" => fullPair hn hp h3 w

def merge (z : X p×X p) (v : V) := if v.2.2=0 then z.1 (v.1,v.2.1,0) else z.2 (v.1,v.2.1,0)

private theorem supported (z : X p×X p) (hz : (F).weight z≠0) :
    (M).weight z.1≠0 ∧ (M).weight z.2≠0 ∧ matchK (read z.1) (read z.2)≠0 := by
  change (M).weight z.1*((M).weight z.2*(matchK (read z.1) (read z.2)/mass hn*_))≠0 at hz
  exact ⟨left_ne_zero_of_mul hz,left_ne_zero_of_mul (right_ne_zero_of_mul hz),
    (div_ne_zero_iff.mp (left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hz)))).1⟩

noncomputable def prime : PrimeLayerLaw p state φ where
  law := (F).map merge
  feasible y hy k := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    obtain ⟨h1,h2,_⟩ := supported hn hp h3 w z hz
    fin_cases k
    · exact layer_feasible .E .L 0 z.1 ((graphLaw_weight_ne_zero G hn _).mp h1)
    · exact layer_feasible .E .L 0 z.2 ((graphLaw_weight_ne_zero G hn _).mp h2)
  queries y hy j := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    have h := (supported hn hp h3 w z hz).2.2
    have e := prod_ne_zero_iff.mp (right_ne_zero_of_mul h) j (mem_univ j)
    change kP p (read z.2 (rot j)-read z.1 j)≠0 at e
    change quadraticChar (ZMod p) (read z.2 (rot j)-read z.1 j)=1
    by_contra bad
    exact e (ite_eq_right bad)
  translate c y := by
    let s := TranslationRepair.shift (V:=V) c
    apply map_weight_equivariant F merge (s.prodCongr s) s _ _ y
    · exact fun z=>full_shift hn hp h3 w c z.1 z.2
    · intro z
      funext v
      change merge _ v=merge z v+c
      dsimp only [merge]
      split <;> rfl

theorem prime_observes : (prime hn φ hp h3 w).law.map project=repl hn hp h3 w := by
  apply law_eq_of_expect
  intro f
  change (((F).map merge).map project).expect f=_
  simp only [FiniteLaw.expect_map]
  exact lift_observes hn hp h3 w f

theorem prime_marginals (k : Fin 2) :
    (prime hn φ hp h3 w).law.map (fun y=>layerOf y k)=(M).map (fun y=>layerOf y k) := by
  apply law_eq_of_expect
  intro f
  change (((F).map merge).map _).expect f=_
  have first := FiniteLaw.expect_map ((F).map merge) (fun y=>layerOf y k) f
  have second := FiniteLaw.expect_map F merge (f ∘ fun y=>layerOf y k)
  have last := FiniteLaw.expect_map M (fun y=>layerOf y k) f
  apply (first.trans second).trans
  apply Eq.trans _ last.symm
  have L : margX F=M := law_ext (full_left hn hp h3 w)
  have R : margY F=M := law_ext (full_right hn hp h3 w)
  let u := fun y : X p=>f (layerOf y 0)
  fin_cases k
  · exact (expect_fst F u).trans (congrArg (fun m=>FiniteLaw.expect m u) L)
  · apply (expect_snd F u).trans ((congrArg (fun m=>FiniteLaw.expect m u) R).trans ?_)
    exact (graphLaw_expect_comp G hn (upLayerSwap _ _) (upLayerSwap_automorphism .E .L) u).symm

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
