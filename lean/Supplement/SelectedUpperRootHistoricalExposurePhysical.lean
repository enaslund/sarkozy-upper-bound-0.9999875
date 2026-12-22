module

public import Supplement.SelectedUpperRootHistoricalExposureGates
public import Supplement.SelectedUpperRootHistoricalDegreeVariance

/-! Relate the number of LL22 completions at a specified right root to
the fraction of feasible root-deleted configurations obeying its ten
remaining oriented edge signs and the injectivity constraint. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.SpectralOne Sarkozy.SpectralD
variable {W : Type*} [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]

private theorem pinned_univ_mem (G : OrientedGraph W) (L : Finset W) (w z : W→ZMod p) :
    z∈pinned G L w univ ↔ z∈injLabellings (ZMod p) G ∧ ∀ v∈L,z v=w v := by
  classical simp [pinned_mem,mem_cfgs,injLabellings]

private theorem full_card (G : OrientedGraph W) (L : Finset W) (w : W→ZMod p) :
    (pinned G L w univ).card=extCount G L w := by
  classical
  unfold extCount
  congr 1
  ext z
  simp only [pinned_univ_mem,mem_filter]

private theorem coordinate_count (G : OrientedGraph W) (L : Finset W) (w : W→ZMod p)
    (k : W) (hk : k∉L) (a : ZMod p) :
    (extCount G (insert k L) (Function.update w k a):ℝ)=
    ∑ z∈pinned G L w (univ.erase k),if a∈vertexAdmissible G (univ.erase k) z k then (1:ℝ) else 0 := by
  classical
  have e : ((injLabellings (ZMod p) G).filter (fun z=>∀v∈insert k L,z v=Function.update w k a v))=
      (pinned G L w univ).filter (fun z=>z k=a) := by
    ext z
    simp only [mem_filter,pinned_univ_mem,forall_mem_insert,Function.update_self]
    have ag (v) (hv : v∈L) := Function.update_of_ne (f:=w) (fun (eq:v=k)=>hk (eq ▸ hv)) a
    constructor
    · rintro ⟨hz,ha,hl⟩
      exact ⟨⟨hz,fun v hv=>(hl v hv).trans (ag v hv)⟩,ha⟩
    · rintro ⟨⟨hz,hl⟩,ha⟩
      exact ⟨hz,ha,fun v hv=>(hl v hv).trans (ag v hv).symm⟩
  have h := pinned_sum G L w (notMem_erase k univ) hk (fun y=>if y k=a then (1:ℝ) else 0)
  rw [insert_erase (mem_univ k)] at h
  simpa only [extCount,e,card_filter, Nat.cast_sum, Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Function.update_self,sum_ite_eq',sum_ite_eq] using h

private theorem gate_iff (G : OrientedGraph W) (L : Finset W) (k : W) (z : W→ZMod p) (a : ZMod p)
    (hl : a∈vertexAdmissible G L z k) :
    a∈vertexAdmissible G (univ.erase k) z k ↔ Gate G k (univ.erase k) (furtherNeighbours G L k) z a := by
  classical
  simp only [vertexAdmissible,mem_filter,mem_univ,true_and] at hl ⊢
  constructor
  · rintro ⟨ha,hin,hout⟩
    refine ⟨ha,fun v hv=>?_⟩
    obtain ⟨⟨hvA,_⟩,he⟩ := (show (v∈univ.erase k ∧ v∉L) ∧ _ from by simpa only [furtherNeighbours,mem_filter,mem_sdiff] using hv)
    exact (sign_iff G k v he _ _).mpr ⟨hout v hvA,hin v hvA⟩
  · rintro ⟨ha,hs⟩
    have incid (v) (hv : v∈univ.erase k) (he : (k,v)∈G.E ∨ (v,k)∈G.E) :
        ((k,v)∈G.E → quadraticChar (ZMod p) (z v-a)=1) ∧ ((v,k)∈G.E → quadraticChar (ZMod p) (a-z v)=1) := by
      by_cases hvl : v∈L
      · exact ⟨hl.2.2 v hvl,hl.2.1 v hvl⟩
      · exact (sign_iff G k v he _ _).mp (hs v (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,hvl⟩,he⟩))
    exact ⟨ha, fun v hv he=>(incid v hv (Or.inr he)).2 he, fun v hv he=>(incid v hv (Or.inl he)).1 he⟩

theorem erased_nonempty (i : Root.LL22.cut.Half) (x : Root.LL22.cut.Half→ZMod p)
    (hx : x∈injLabellings (ZMod p) Root.LL22.halfGraph) (hN : Root.LL22.Ncount x≠0) :
    (pinned Root.LL22.G Root.LL22.cut.half (Root.LL22.glue x x) (univ.erase (Root.LL22.cut.flip i.val))).Nonempty := by
  classical
  let k := Root.LL22.cut.flip i.val
  have h := pinned_card Root.LL22.G Root.LL22.cut.half (Root.LL22.glue x x) (notMem_erase k univ) (Root.LL22.cut.flip_not_mem i.prop)
  rw [insert_erase (mem_univ k),full_card,←Root.LL22.Ncount_eq_extCount hx] at h
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
  exact hN (by exact_mod_cast h)

theorem completions_eq_fraction (i : Root.LL22.cut.Half) (x : Root.LL22.cut.Half→ZMod p)
    (hx : x∈injLabellings (ZMod p) Root.LL22.halfGraph) (a : ZMod p) (ha : a∈DegreeBounds.allowed i x) :
    DegreeBounds.completions i x a =
      ((pinned Root.LL22.G Root.LL22.cut.half (Root.LL22.glue x x) (univ.erase (Root.LL22.cut.flip i.val))).card:ℝ) *
      fraction Root.LL22.G Root.LL22.cut.half (Root.LL22.glue x x) (Root.LL22.cut.flip i.val)
        (univ.erase (Root.LL22.cut.flip i.val)) (furtherNeighbours Root.LL22.G Root.LL22.cut.half (Root.LL22.cut.flip i.val)) a := by
  classical
  let D := Root.LL22
  let k := D.cut.flip i.val
  let L := D.cut.half
  let w := D.glue x x
  let A := univ.erase k
  have hk : k∉L := D.cut.flip_not_mem i.prop
  have hl := TraceMixing.mem_vertexAdmissible_of_feasible D.G (Cx.fixLab_feasible D hx i ha) hk
  change Function.update w k a k ∈ vertexAdmissible D.G L (Function.update w k a) k at hl
  rw [Function.update_self,TraceMixing.vertexAdmissible_congr D.G
    (fun v hv=>Function.update_of_ne (fun (eq:v=k)=>hk (eq ▸ hv)) a w) k] at hl
  change (Cx.NcountAt D x i a:ℝ)=((pinned D.G L w A).card:ℝ)*fraction D.G L w k A (furtherNeighbours D.G L k) a
  rw [Cx.NcountAt_eq_extCount D hx i a]
  change (extCount D.G (insert k L) (Function.update w k a):ℝ)=_
  rw [coordinate_count D.G L w k hk a]
  change (∑ z∈pinned D.G L w A,if a∈vertexAdmissible D.G A z k then (1:ℝ) else 0)=_
  have e (z) (hz : z∈pinned D.G L w A) : a∈vertexAdmissible D.G A z k ↔ Gate D.G k A (furtherNeighbours D.G L k) z a := by
    apply gate_iff
    rwa [TraceMixing.vertexAdmissible_congr D.G ((pinned_mem D.G L w).mp hz).2.2 k]
  unfold fraction
  have he : (∑ z∈pinned D.G L w A,if a∈vertexAdmissible D.G A z k then (1:ℝ) else 0)=
      ∑ z∈pinned D.G L w A,if Gate D.G k A (furtherNeighbours D.G L k) z a then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro z hz
    simp only [e z hz]
  rw [he]
  by_cases hn : (pinned D.G L w A).Nonempty
  · have hd : ((pinned D.G L w A).card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr hn).ne'
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
