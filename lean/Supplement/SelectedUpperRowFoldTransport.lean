module

public import Supplement.SelectedUpperRowVerified
public import Sarkozy.JointRows.CollBridge

/-! Transport of the normalized folded covariance through the actual
matching marginal. Equalities of kernels are needed only on its support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedEdge
open Finset Sarkozy.PartV Sarkozy.BlockRows Sarkozy.FiveType Sarkozy.FiveType.Blocks
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

omit [DecidableEq X] in
private theorem form_congr (μ : FiniteLaw X) {K J : X→X→ℝ}
    (h : ∀ x y,μ.weight x≠0 → μ.weight y≠0 → K x y=J x y) (f g) :
    kf μ K f g=kf μ J f g := by
  unfold kf
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hx : μ.weight x=0
  · simp only [hx,zero_mul]
  by_cases hy : μ.weight y=0
  · simp only [hy,mul_zero,zero_mul]
  rw [h x y hx hy]

theorem normalized_rows (E F : FiniteLaw (Fin 3→X)) (b : X) (e : X≃Y)
    (μ : FiniteLaw Y) (hμ : ∀ x,(nubOf E b).weight x=μ.weight (e x))
    (K : Y→Y→ℝ) {d : ℝ} (hd : d≠0)
    (hK : ∀ x y,(nubOf E b).weight x≠0 → (nubOf E b).weight y≠0 →
      kernelOf E F b x y=d*K (e x) (e y)) :
    let ν := nubOf E b
    let T := fun x y=>K x y/kf μ K (fun _=>1) (fun _=>1)
    (∀ x y,ν.weight x≠0 → ν.weight y≠0 → foldUnit E F b x y=T (e x) (e y)) ∧
    (∀ x,ν.weight x≠0 → kone ν (foldUnit E F b) x=kone μ T (e x)) ∧
    (∀ y,ν.weight y≠0 → kone' ν (foldUnit E F b) y=kone' μ T (e y)) := by
  let ν := nubOf E b
  let N := kf μ K (fun _=>1) (fun _=>1)
  have mass : midDens E F b=d*N := by
    unfold midDens
    rw [form_congr ν hK]
    have h : kf ν (fun x y=>d*K (e x) (e y)) (fun _=>1) (fun _=>1)=
        d*kf ν (fun x y=>K (e x) (e y)) (fun _=>1) (fun _=>1) := by
      unfold kf
      simp only [mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    rw [h,kf_equiv e hμ (T':=K) (fun _ _=>rfl)]
  let T := fun x y=>K x y/N
  have eq (x y) (hx : ν.weight x≠0) (hy : ν.weight y≠0) : foldUnit E F b x y=T (e x) (e y) := by
    unfold foldUnit
    rw [hK x y hx hy,mass,mul_div_mul_left _ _ hd]
  have row (x) (hx : ν.weight x≠0) : kone ν (foldUnit E F b) x=kone μ T (e x) := by
    rw [←kone_equiv e hμ (T':=T) (fun _ _=>rfl)]
    apply sum_congr rfl
    intro y _
    by_cases hy : ν.weight y=0
    · change ν.weight y*_=ν.weight y*_
      simp only [hy,zero_mul]
    · rw [eq x y hx hy]
  have col (y) (hy : ν.weight y≠0) : kone' ν (foldUnit E F b) y=kone' μ T (e y) := by
    rw [←kone'_equiv e hμ (T':=T) (fun _ _=>rfl)]
    apply sum_congr rfl
    intro x _
    by_cases hx : ν.weight x=0
    · change ν.weight x*_=ν.weight x*_
      simp only [hx,zero_mul]
    · rw [eq x y hx hy]
  exact ⟨eq,row,col⟩

theorem folded_transfer (E F : FiniteLaw (Fin 3→X)) (b : X) (e : X≃Y)
    (μ : FiniteLaw Y) (hμ : ∀ x,(nubOf E b).weight x=μ.weight (e x))
    (K : Y→Y→ℝ) {d : ℝ} (hd : d≠0)
    (hK : ∀ x y,(nubOf E b).weight x≠0 → (nubOf E b).weight y≠0 →
      kernelOf E F b x y=d*K (e x) (e y)) {r : ℝ}
    (H : FormBound μ (foldCov μ (fun x y=>K x y/kf μ K (fun _=>1) (fun _=>1))) r) :
    FormBound (nubOf E b) (foldCov (nubOf E b) (foldUnit E F b)) r := by
  let ν := nubOf E b
  let T := fun x y=>K x y/kf μ K (fun _=>1) (fun _=>1)
  obtain ⟨eq,row,col⟩ := normalized_rows E F b e μ hμ K hd hK
  intro f g
  have eq' (x y) (hx : ν.weight x≠0) (hy : ν.weight y≠0) :
      foldCov ν (foldUnit E F b) x y=foldCov μ T (e x) (e y) := by
    unfold foldCov
    rw [eq x y hx hy,row x hx,col y hy]
  rw [form_congr ν eq',kf_equiv e hμ (T':=foldCov μ T) (fun _ _=>rfl),
    nrm_equiv e hμ f,nrm_equiv e hμ g]
  exact H _ _

theorem marginal_transfer (E F : FiniteLaw (Fin 3→X)) (b : X) (e : X≃Y)
    (μ : FiniteLaw Y) (hμ : ∀ x,(nubOf E b).weight x=μ.weight (e x))
    (K : Y→Y→ℝ) {d : ℝ} (hd : d≠0)
    (hK : ∀ x y,(nubOf E b).weight x≠0 → (nubOf E b).weight y≠0 →
      kernelOf E F b x y=d*K (e x) (e y)) {r : ℝ}
    (H : nrm μ (fun x=>kone μ (fun x y=>K x y/kf μ K (fun _=>1) (fun _=>1)) x-1)≤r) :
    nrm (nubOf E b) (fun x=>kone (nubOf E b) (foldUnit E F b) x-1)≤r := by
  let ν := nubOf E b
  let T := fun x y=>K x y/kf μ K (fun _=>1) (fun _=>1)
  have row := (normalized_rows E F b e μ hμ K hd hK).2.1
  have n : nrm ν (fun x=>kone ν (foldUnit E F b) x-1)=nrm ν (fun x=>kone μ T (e x)-1) := by
    unfold nrm ip FiniteLaw.expect
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases h : ν.weight x=0
    · simp only [h,zero_mul]
    · change ν.weight x*((kone ν (foldUnit E F b) x-1)*(kone ν (foldUnit E F b) x-1))=_
      have eq : kone ν (foldUnit E F b) x=kone μ T (e x) := row x h
      rw [eq]
  rw [n,nrm_equiv e hμ]
  simpa only [Equiv.apply_symm_apply] using H

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedEdge
