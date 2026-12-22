module

public import Supplement.SelectedUpperRowLayerFoldPins

/-! The signed kernel on the strict six-site reference, with all 18 fold
edges, all nonstar masks and the exact cross-injection correction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.UpperRecords Sarkozy.Peyre
open LayerCycles (Y M)

variable {p : ℕ} [Fact p.Prime]

def cells (b : Y p) (i : I) := LayerCycles.allowed b i.1 i.2

theorem reindex_mem (b : Y p) (hb : Function.Injective (fun i : I=>b i.1 i.2)) (x : I→ZMod p) :
    reindex p x ∈ pinLab (M b) (pins b) ↔ x∈Coll.strictSet (cells b) := by
  rw [mem_pinLab]
  simp only [Coll.strictSet,mem_filter,mem_univ,true_and,cell b hb]
  change (Function.Injective (x ∘ order.symm) ∧ ∀ i,x (order.symm i) ∈ cells b (order.symm i)) ↔ _
  constructor
  · rintro ⟨inj,ha⟩
    refine ⟨fun i j h => ?_,fun i=>by simpa using ha (order i)⟩
    apply order.injective
    apply inj
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h
  · exact fun h=>⟨h.1.comp order.symm.injective,fun i=>h.2 _⟩

theorem strict_card (b : Y p) (hb : Function.Injective (fun i : I=>b i.1 i.2)) :
    (Coll.strictSet (cells b)).card=(pinLab (M b) (pins b)).card := by
  apply card_bij (fun x _=>reindex p x)
  · exact fun x h=>(reindex_mem b hb x).mpr h
  · exact fun _ _ _ _ h=>(reindex p).injective h
  · intro y hy
    refine ⟨(reindex p).symm y,(reindex_mem b hb _).mp ?_,(reindex p).apply_symm_apply y⟩
    simpa using hy

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun i : I=>b i.1 i.2))

theorem flat_weight (x : Flat p) : (flatRef hp h3 W b hb).weight x =
    if x∈pinLab (M b) (pins b) then ((pinLab (M b) (pins b)).card:ℝ)⁻¹ else 0 := by
  change (strictRef hp h3 W b hb).weight ((reindex p).symm x)=_
  rw [show (strictRef hp h3 W b hb).weight ((reindex p).symm x) = _ from Coll.strict_product_weight (cells b)
    (fun i=>LayerCycles.allowed_pos hp h3 W b hb i.1 i.2) (injective_pos hp h3 W b hb) _,
    strict_card b hb]
  have H := reindex_mem b hb ((reindex p).symm x)
  rw [(reindex p).apply_symm_apply] at H
  by_cases hx : x∈pinLab (M b) (pins b)
  · simp [hx,H.mp hx]
  · rw [ite_eq_right (fun e=>hx (H.mpr e)),ite_eq_right hx]

theorem raw (h4 : Sarkozy.Extraction.FourCycleBound p) :
    PerpBound (flatRef hp h3 W b hb) (Coll.rawKer sign) ((1631/100)*(√(p:ℝ))⁻¹) := by
  let μ := flatRef hp h3 W b hb
  let r := (√(p:ℝ))⁻¹
  have ns := Extraction.nonstar hp W h4 _ (middle_card b) _ (pin_signs b) (pin_mem b) (pin_count b) μ
    (flat_weight hp h3 W b hb)
  have col := Extraction.collision hp W _ (middle_card b) _ (pin_signs b) (pin_mem b) (pin_count b) μ
    (flat_weight hp h3 W b hb)
  intro f g hf hg
  have eq : kf μ (Coll.rawKer sign) f g = kf μ (Coll.starKer sign) f g +
      kf μ (Coll.nsKer sign) f g - kf μ (pinKer sign) f g := by
    simp only [kf,Coll.rawKer_expansion,mul_add,mul_sub,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_one]
    have zero : ∑ x,∑ y,μ.weight x*μ.weight y*(f x*g y)=0 := by
      calc
        _ = μ.expect f * μ.expect g := by
          unfold FiniteLaw.expect
          rw [sum_mul]
          apply sum_congr rfl
          intro x _
          rw [mul_sum]
          exact sum_congr rfl fun y _=>by ring
        _ = 0 := by rw [hf,zero_mul]
    rw [zero,zero_add]
  have hstar := strict_star hp h3 W b hb f g hf hg
  have budget : 1544/100*r+8650752*r^2+4608*r^2≤(1631/100)*r := by
    have hr : 0≤r := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right (RowFoldE.inv_sqrt_le hp) hr]
  rw [eq]
  have H := ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hstar (ns f g)) (col f g))
  apply H.trans
  have B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget (FiveType.nrm_nonneg μ f)) (FiveType.nrm_nonneg μ g)
  dsimp only [μ,r] at *
  linarith only [B]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
