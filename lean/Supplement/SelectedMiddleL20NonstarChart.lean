module

public import Supplement.SelectedMiddleL20Nonstar
public import Sarkozy.L20Cap.StarsX1

/-! Transport of the chamber's raw nonstar expansion through the concrete
six-label chart, including the direction of every signed edge. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.SpectralD
open Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

private noncomputable def entry := slot.prodCongr slot
private noncomputable def onSets : Finset (Fin 6×Fin 6) ≃ Finset (Half×Half) := Equiv.finsetCongr entry

private theorem mem_entry (S : Finset (Fin 6×Fin 6)) (e : Fin 6×Fin 6) :
    entry e ∈ onSets S ↔ e∈S := by
  change entry e ∈ S.map entry.toEmbedding ↔ e∈S
  exact mem_map' _

private theorem is_nonstar (S : Finset (Fin 6×Fin 6)) : IsNonstar (onSets S) ↔ IsNonstar S := by
  simp only [isNonstar_iff]
  constructor
  · rintro ⟨e,he,f,hf,ha,hb⟩
    obtain ⟨e,rfl⟩ := entry.surjective e
    obtain ⟨f,rfl⟩ := entry.surjective f
    exact ⟨e,(mem_entry S e).mp he,f,(mem_entry S f).mp hf,
      fun h => ha (congrArg slot h),fun h => hb (congrArg slot h)⟩
  · rintro ⟨e,he,f,hf,ha,hb⟩
    exact ⟨entry e,(mem_entry S e).mpr he,entry f,(mem_entry S f).mpr hf,
      fun h => ha (slot.injective h),fun h => hb (slot.injective h)⟩

private theorem cross_entry (e : Fin 6×Fin 6) : entry e ∈ cut.crossPairs ↔ e∈Ex16 := by
  simp only [Cuts.SpecData.crossPairs,Ex16,mem_filter,mem_univ,true_and]
  change cut.sgn (slot e.1) (slot e.2)≠0 ↔ _
  rw [signs]

private theorem nonstars_entry (S : Finset (Fin 6×Fin 6)) :
    onSets S ∈ nonstars cut.crossPairs ↔ S∈nonstars Ex16 := by
  rw [mem_nonstars,mem_nonstars,is_nonstar]
  apply and_congr_left'
  constructor
  · intro h e he; exact (cross_entry e).mp (h ((mem_entry S e).mpr he))
  · intro h e he; obtain ⟨e,rfl⟩ := entry.surjective e
    exact (cross_entry e).mpr (h ((mem_entry S e).mp he))

theorem nonstar_entry (x y : Fin 6→ZMod p) : Cx.nsKer cut (carry x) (carry y)=Kns x y := by
  rw [Cx.nsKer_eq,Kns]
  have he : (nonstars Ex16).map onSets.toEmbedding=nonstars cut.crossPairs := by
    ext S
    obtain ⟨S,rfl⟩ := onSets.surjective S
    rw [nonstars_entry]; exact mem_map' _
  rw [←he,sum_map]
  apply sum_congr rfl; intro S _
  change (∏ e ∈ S.map entry.toEmbedding,chiPair cut.sgn e (carry x) (carry y))=_
  rw [prod_map]
  apply prod_congr rfl; intro e _
  simp only [one_mul]
  unfold chiPair
  simp [entry,carry,signs]

theorem selected_nonstar_of_chart {c : ℝ} (hc : 0≤c)
    (hne : (injLabellings (ZMod p) G6).Nonempty)
    (h : ∀ f g : (Fin 6→ZMod p)→ℝ,
      |(graphLaw G6 hne).expect (fun x => f x*(graphLaw G6 hne).expect (fun y => Kns x y*g y))|≤
        c*Real.sqrt ((graphLaw G6 hne).expect (fun x => f x^2))*Real.sqrt ((graphLaw G6 hne).expect (fun y => g y^2)))
    (hn : (injLabellings (ZMod p) cut.G).Nonempty) (v : EuclideanSpace ℝ (Half→ZMod p)) :
    ‖Cx.nsOp cut hn v‖≤c*‖v‖ := by
  apply Cx.kernelOp_norm_le_of_bilinear _ _ hc _ v
  intro f g
  have T := graphLaw_iso (F:=ZMod p) G6 cut.halfGraph slot incidence hne (cut.half_nonempty hn)
  simp only [Cuts.SpecData.halfLaw]
  rw [T _,T (fun x => f x^2),T (fun x => g x^2)]
  have e (x : Fin 6→ZMod p) : (graphLaw cut.halfGraph (cut.half_nonempty hn)).expect
      (fun y => Cx.nsKer cut (carry x) y*g y)=(graphLaw G6 hne).expect (fun y => Kns x y*g (carry y)) := by
    rw [T]
    apply FiniteLaw.expect_congr; intro y
    change Cx.nsKer cut (carry x) (carry y)*_ = _; rw [nonstar_entry]; rfl
  change |(graphLaw G6 hne).expect (fun x => f (carry x)*(graphLaw cut.halfGraph _).expect
    (fun y => Cx.nsKer cut (carry x) y*g y))|≤_
  simp_rw [e]
  exact h (f ∘ carry) (g ∘ carry)

end Sarkozy.RecordInduction.MiddleRoot.L20
