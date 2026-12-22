module

public import Supplement.SelectedMiddleCoherentLayerTilt
public import Sarkozy.PartV.CoherentCollisionWeight

/-! The layer chart for the exceptional matching count and a uniform cube density
for its six labels. Each half vertex has at most two earlier neighbors, so the
sequential lower count alone suffices for the rare matching contribution. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer

open Finset Sarkozy.Labellings Sarkozy.BlockAdapter Sarkozy.PartV
open Sarkozy.SpectralD Sarkozy.MiddlePrimeInputs

def chartIndex (side : Bool) (u : L21.Half) : CoherentDictionary.Half true side :=
  ⟨(u.val.1,if side then 0 else 1),by cases side <;> decide +revert⟩

theorem chartIndex_bijective (side : Bool) : Function.Bijective (chartIndex side) := by
  cases side <;> decide +kernel

noncomputable def chartEquiv (side : Bool) : L21.Half ≃ CoherentDictionary.Half true side :=
  Equiv.ofBijective _ (chartIndex_bijective side)

private theorem chart_left : ∀ i : L21.Half, (chartEquiv true i).val=i.val := by
  intro i
  exact Prod.ext rfl ((mem_layerHalf (ZMod 6) i.val).mp i.property).symm
private theorem chart_right : ∀ i : L21.Half, (chartEquiv false i).val=L21.cut.cut.flip i.val := by
  rintro ⟨⟨j,k⟩,hk⟩
  have ek : k=0 := (mem_layerHalf (ZMod 6) (j,k)).mp hk
  subst k
  rfl

variable {p : ℕ}

noncomputable def chartLabels (side : Bool) : (L21.Half→ZMod p) ≃ (CoherentDictionary.Half true side→ZMod p) where
  toFun x := x ∘ (chartEquiv side).symm
  invFun b := b ∘ chartEquiv side
  left_inv _ := by funext _;simp
  right_inv _ := by funext _;simp

variable [Fact p.Prime]

omit [Fact p.Prime] in
theorem glue_chart (x y : L21.Half→ZMod p) :
    L21.cut.glue x y=CoherentDictionary.joinHalves true (chartLabels true x) (chartLabels false y) := by
  funext v
  by_cases h : CoherentDictionary.cutSide true v=true
  · let i := (chartEquiv true).symm ⟨v,h⟩
    have e : (chartEquiv true i).val=v := congrArg Subtype.val ((chartEquiv true).apply_symm_apply ⟨v,h⟩)
    rw [←e,CoherentDictionary.joinHalves_left,chart_left]
    change L21.cut.glue x y i.val=x ((chartEquiv true).symm (chartEquiv true i))
    rw [(chartEquiv true).symm_apply_apply]
    exact Cx.glue_half L21.cut x y i.property
  · have h' := Bool.eq_false_iff.mpr h
    let i := (chartEquiv false).symm ⟨v,h'⟩
    have e : (chartEquiv false i).val=v := congrArg Subtype.val ((chartEquiv false).apply_symm_apply ⟨v,h'⟩)
    rw [←e,CoherentDictionary.joinHalves_right,chart_right]
    change L21.cut.glue x y (L21.cut.cut.flip i.val)=y ((chartEquiv false).symm (chartEquiv false i))
    rw [(chartEquiv false).symm_apply_apply]
    exact Cx.glue_flip L21.cut x y i

private noncomputable def halfOrder := (List.finRange 6).map L21.v

private theorem degree_two : ∀ (A : Finset L21.Half) i, nbrCount L21.cut.halfGraph A i≤2 := by decide +kernel

private theorem step_floor {p : ℕ} (hp : 2^24≤p) {t : ℕ} (ht : t≤2) : (p:ℝ)/8≤ stepLower p 6 t := by
  have cp : (100:ℝ)≤p := by exact_mod_cast (show 100≤p by omega)
  unfold stepLower;apply LE.le.trans _ (le_max_right _ _)
  interval_cases t <;> norm_num [softError,gradedA,gradedB] <;> linarith only [cp]

private theorem half_count {p : ℕ} [Fact p.Prime] (hp : 2^24≤p) (w : WeilBound (ZMod p)) :
    ((p:ℝ)/8)^6≤(injLabellings (ZMod p) L21.cut.halfGraph).card := by
  have h : ∀ (l : List L21.Half) (A : Finset L21.Half), ((p:ℝ)/8)^l.length≤lowerProd L21.cut.halfGraph p 6 A l := by
    intro l;induction l with
    | nil => intro A;simp only [List.length_nil,pow_zero,lowerProd,le_rfl]
    | cons b l ih =>
      intro A;rw [List.length_cons,pow_succ',lowerProd]
      exact mul_le_mul (step_floor hp (degree_two A b)) (ih (insert b A)) (by positivity) (le_trans (by positivity : 0≤(p:ℝ)/8) (step_floor hp (degree_two A b)))
  have upper := lowerProd_le_card_inj w L21.cut.halfGraph (show Fintype.card L21.Half≤6 by decide +kernel)
    halfOrder (by decide +kernel) (by decide +kernel)
  rw [ZMod.card] at upper
  exact (h halfOrder ∅).trans upper

theorem physical_cube_cap (hp : 2^24≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (b : L21.Half→ZMod p) : (L21.cut.halfLaw hn).weight b≤262144/(p:ℝ)^6 := by
  change (if b∈injLabellings (ZMod p) L21.cut.halfGraph then 1/((injLabellings (ZMod p) L21.cut.halfGraph).card:ℝ) else 0)≤_
  split
  · have cap := half_count hp w
    have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have cnt : 0<((injLabellings (ZMod p) L21.cut.halfGraph).card:ℝ) := by exact_mod_cast (L21.cut.half_nonempty hn).card_pos
    rw [div_le_div_iff₀ cnt (pow_pos pp _)]
    linarith only [cap]
  · positivity

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
