module

public import Supplement.SelectedMiddleCoherentLayerCollisionChart
public import Sarkozy.PartV.CoherentDictionarySymmetry
public import Supplement.SelectedMiddleCoherentPhysicalLinear

/-! For a fixed feasible half, a score larger than 15 requires one of the
three-coordinate matchings in the coherent dictionary. The second half has the
physical graph law throughout. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer

open Finset Sarkozy.Labellings Sarkozy.BlockAdapter Sarkozy.PartV Sarkozy.BlockInputs
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD

variable {p : ℕ} [Fact p.Prime]

noncomputable def traceScore (x y : L21.Half→ZMod p) := coherentScore p CoherentDictionary.dictionary39 (L21.cut.glue x y)
noncomputable def exceptionalIndicator (x y : L21.Half→ZMod p) : ℝ := if 15 < |traceScore x y| then 1 else 0

private theorem flip_layer : L21.cut.cut.flip=layerSwapMap (ZMod 6) := by
  apply Equiv.ext; rintro ⟨j,k⟩; fin_cases k <;> rfl

theorem score_symmetric (x y : L21.Half→ZMod p) : traceScore y x=traceScore x y := by
  unfold traceScore
  rw [glue_swap,flip_layer]
  exact coherentScore39_layerSwap p (L21.cut.glue x y)

theorem indicator_nonnegative (x y : L21.Half→ZMod p) : 0≤exceptionalIndicator x y := by unfold exceptionalIndicator;split <;> norm_num

private theorem injective_of_weight (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (x : L21.Half→ZMod p)
    (hx : (L21.cut.halfLaw hn).weight x≠0) : Function.Injective x := by
  have mem : x∈injLabellings (ZMod p) L21.cut.halfGraph := by
    by_contra h; apply hx
    change (if x∈injLabellings (ZMod p) L21.cut.halfGraph then _ else 0)=0
    simp only [ite_eq_right h]
  have inj := ((mem_injLabellings_iff_feasible L21.cut.halfGraph x).mp mem).1
  exact fun i j h=>inj i (mem_univ i) j (mem_univ j) h

theorem exceptional_row (hp : 2^45≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (x : L21.Half→ZMod p) (hx : (L21.cut.halfLaw hn).weight x≠0) :
    (L21.cut.halfLaw hn).expect (exceptionalIndicator x)≤144*262144/(p:ℝ)^3 := by
  classical
  let μ := L21.cut.halfLaw hn
  let a := chartLabels true x
  let e := chartLabels (p:=p) false
  let W := fun b=> μ.weight (e.symm b)
  have wa (b) : 0≤W b := μ.nonneg _
  have cap (b) : W b≤262144/(p:ℝ)^6 := physical_cube_cap (by omega) w hn _
  have ai : Function.Injective a := (injective_of_weight hn x hx).comp (chartEquiv true).symm.injective
  have raw := CoherentDictionary.exceptional_mass true a ai W wa 262144 (by norm_num) cap
  have sr : 1/Real.sqrt p≤1 := by rw [one_div];exact inv_le_one_of_one_le₀ ((Real.le_sqrt zero_le_one (by positivity)).mpr (by exact_mod_cast (show 1≤p by omega)))
  apply LE.le.trans _ (raw.trans_eq (by ring))
  change (∑ y,μ.weight y*exceptionalIndicator x y)≤_
  rw [←e.symm.sum_comp (fun y=>μ.weight y*exceptionalIndicator x y)]
  unfold CubePins.mass
  rw [sum_filter]
  apply sum_le_sum;intro b _
  by_cases wb : W b=0
  · change W b*_≤ if _ then W b else 0
    simp only [wb,zero_mul,ite_self,le_rfl]
  · have bi : Function.Injective b := by
      have inv := injective_of_weight hn (e.symm b) wb
      have i : Function.Injective (chartLabels false (e.symm b)) := inv.comp (chartEquiv false).symm.injective
      simpa only [e,Equiv.apply_symm_apply] using i
    have q : traceScore x (e.symm b)=coherentScore p CoherentDictionary.dictionary39 (CoherentDictionary.joinHalves true a b) := by
      unfold traceScore;rw [glue_chart,show chartLabels false (e.symm b)=b from e.apply_symm_apply b]
    by_cases hit : CoherentDictionary.Exceptional true a b
    · simp only [ite_eq_left hit]
      change W b*exceptionalIndicator x (e.symm b) ≤ W b
      apply mul_le_of_le_one_right (wa b)
      unfold exceptionalIndicator;split <;> norm_num
    · have hb := CoherentDictionary.score_off_exceptional w true a b bi hit
      have good : ¬ 15 < |traceScore x (e.symm b)| := by rw [q];linarith only [hb,sr]
      simp only [exceptionalIndicator,ite_eq_right good,mul_zero,ite_eq_right hit,le_rfl]

theorem exceptional_form (hp : 2^45≤p) (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (f g : (L21.Half→ZMod p)→ℝ) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ exceptionalIndicator f g|≤(144*262144/(p:ℝ)^3)*nrm μ f*nrm μ g := by
  intro μ
  have sym (x y : L21.Half→ZMod p) : exceptionalIndicator x y=exceptionalIndicator y x := by
    unfold exceptionalIndicator;rw [score_symmetric x y]
  apply L20.Tilted.Coherent.bilinear μ exceptionalIndicator sym _ f g
  intro u
  exact Sarkozy.L20Cap.schur_test μ exceptionalIndicator indicator_nonnegative sym (fun x hx=>exceptional_row hp w hn x hx.ne') u

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
