module

public import Sarkozy.SpectralOne.Marginal
public import Sarkozy.TraceMixing.PairCount
public import Sarkozy.ProbabilityConstructions

/-! Counting admissible extensions of a pinned graph by a single coordinate.
The probability on the graph with this coordinate erased weights each
partial labelling by the size of its actual admissible fibre. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.SpectralOne

variable {p : ℕ} [Fact p.Prime] {W : Type*} [Fintype W] [DecidableEq W]
variable (G : OrientedGraph W) (L : Finset W) (x : W→ZMod p)

/-- Feasible configurations on the active vertices, with the values on
the pinned vertices fixed. They are extended by zero off the active set. -/
noncomputable def pinned (A : Finset W) : Finset (W→ZMod p) := by
  classical exact (cfgs A).filter fun z => Feasible (ZMod p) G A z ∧ ∀ v∈L,z v=x v

theorem pinned_mem {A : Finset W} {z : W→ZMod p} :
    z∈pinned G L x A ↔ z∈cfgs A ∧ Feasible (ZMod p) G A z ∧ ∀ v∈L,z v=x v := by
  classical exact mem_filter

private theorem insert_feasible {A : Finset W} {j : W} (hj : j∉A) (z : W→ZMod p) (b : ZMod p) :
    Feasible (ZMod p) G (insert j A) (Function.update z j b) ↔
      Feasible (ZMod p) G A z ∧ b∈vertexAdmissible G A z j := by
  have hag (w) (hw : w∈A) : Function.update z j b w=z w := Function.update_of_ne (fun (he : w=j)=>hj (he ▸ hw)) _ _
  constructor
  · intro h
    refine ⟨TraceMixing.feasible_congr' G hag (TraceMixing.feasible_mono G (subset_insert _ _) h),?_⟩
    have ha := TraceMixing.mem_vertexAdmissible_of_feasible G h hj
    rwa [Function.update_self,TraceMixing.vertexAdmissible_congr G hag j] at ha
  · exact fun h=>feasible_insert h.1 hj h.2

theorem pinned_sum {A : Finset W} {j : W} (hj : j∉A) (hl : j∉L) (f : (W→ZMod p)→ℝ) :
    ∑ z∈pinned G L x (insert j A),f z =
      ∑ z∈pinned G L x A, ∑ b∈vertexAdmissible G A z j,f (Function.update z j b) := by
  classical
  have hpin (z : W→ZMod p) (b : ZMod p) :
      (∀ v∈L,Function.update z j b v=x v) ↔ (∀ v∈L,z v=x v) := by
    constructor <;> intro h v hv
    · simpa only [Function.update_of_ne (fun (he : v=j)=>hl (he ▸ hv))] using h v hv
    · rw [Function.update_of_ne (fun (he : v=j)=>hl (he ▸ hv))]
      exact h v hv
  unfold pinned
  rw [sum_filter,sum_cfgs_insert hj,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases hz : Feasible (ZMod p) G A z ∧ ∀ v∈L,z v=x v
  · rw [ite_eq_left hz,←sum_filter]
    apply sum_congr _ fun _ _=>rfl
    ext b
    simp only [mem_filter,mem_univ,true_and,insert_feasible G hj,hpin,hz.1]
    exact and_iff_left hz.2
  · rw [ite_eq_right hz]
    apply sum_eq_zero
    intro b _
    rw [ite_eq_right]
    rintro ⟨hf,ha⟩
    exact hz ⟨((insert_feasible G hj z b).mp hf).1,(hpin z b).mp ha⟩

theorem pinned_card {A : Finset W} {j : W} (hj : j∉A) (hl : j∉L) :
    ((pinned G L x (insert j A)).card:ℝ) =
      ∑ z∈pinned G L x A,((vertexAdmissible G A z j).card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using pinned_sum G L x hj hl (fun _=>1)

noncomputable def fibreLaw (A : Finset W) (j : W) (hj : j∉A) (hl : j∉L)
    (hn : (pinned G L x (insert j A)).Nonempty) : FiniteLaw (pinned G L x A) where
  weight z := (vertexAdmissible G A z.val j).card / ((pinned G L x (insert j A)).card:ℝ)
  nonneg z := by positivity
  total := by
    rw [←sum_div]
    have hh : (∑ z : pinned G L x A, ((vertexAdmissible G A z.val j).card:ℝ)) = _ :=
      sum_attach (pinned G L x A) (fun z=>((vertexAdmissible G A z j).card:ℝ))
    rw [hh,←pinned_card G L x hj hl,div_self]
    exact_mod_cast (card_pos.mpr hn).ne'

/-- Uniformly averaging the completed pinned configurations is exactly
averaging the uniform conditional coordinate under the size-biased fibre law. -/
theorem fibre_average {A : Finset W} {j : W} (hj : j∉A) (hl : j∉L)
    (hn : (pinned G L x (insert j A)).Nonempty) (f : (W→ZMod p)→ℝ) :
    (∑ z∈pinned G L x (insert j A),f z)/((pinned G L x (insert j A)).card:ℝ)=
      (fibreLaw G L x A j hj hl hn).expect (fun z=>(∑ b∈vertexAdmissible G A z.val j,f (Function.update z.val j b)) /
        ((vertexAdmissible G A z.val j).card:ℝ)) := by
  rw [pinned_sum G L x hj hl,FiniteLaw.expect]
  change _=∑ z : pinned G L x A, ((vertexAdmissible G A z.val j).card:ℝ)/((pinned G L x (insert j A)).card:ℝ)*_
  rw [←sum_attach (pinned G L x A) (fun z=>(∑ b∈vertexAdmissible G A z j,f (Function.update z j b)))]
  rw [sum_div]
  apply sum_congr rfl
  intro z _
  by_cases hb : (vertexAdmissible G A z.val j).Nonempty
  · have hd : ((vertexAdmissible G A z.val j).card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr hb).ne'
    field_simp [hd]
  · rw [not_nonempty_iff_eq_empty.mp hb]
    simp

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
