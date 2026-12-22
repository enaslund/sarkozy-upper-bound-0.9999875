module

public import Supplement.PhysicalUpperSoftNineRatios
public import Supplement.PhysicalUpperSoftNineMarginalWeights

/-! Domination of the full old and softened marginals, including the zero
weights outside the injective graph-law support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.F7Repair Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

noncomputable abbrev oldFloor (p : ℕ) (k : Fin 3) := marginalFloor p k (oldCap k) (oldTraceTable k) (oldRestPrice k)
noncomputable abbrev newFloor (p : ℕ) (k : Fin 3) := marginalFloor p k (newCap k) (newTraceTable k) (newRestPrice k)

def Within (base wt floor : ℝ) : Prop := base*floor≤wt ∧ wt≤base*floor⁻¹

theorem physical_weight_bounds (hp : 2^47≤p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) :
    let ν := rawPair hn φ w hp
    let μ := graphLaw _ hn
    let m := oldMarginal hn₂
    0<oldFloor p k ∧ 0<newFloor p k ∧ ∀ x : HalfSpace p k,
      Within (μ.weight x) (m.weight x) (oldFloor p k) ∧ Within (μ.weight x) (mX ν x) (newFloor p k) ∧
      Within (μ.weight x) (mY ν x) (newFloor p k) := by
  obtain ⟨o,n⟩ := physical_pointwise_rows hp h3 (weilBound_of_target w p (by omega)) h4 hn φ changed
  refine ⟨o.1,n.1,?_⟩
  intro x
  let μ := halfLaw hn
  let v := reader p k x
  have e₀ := old_chart_weight h3 hn hn₂ x
  obtain ⟨e₁,e₂⟩ := new_chart_weights w hp hn φ x
  rw [e₀,e₁,e₂,base_chart_weight hn x]
  have applyRow (D : Coeff) (d : ℝ) (h : PointwiseRows hn D d) (flip : Bool) :
      Within (μ.weight v) (μ.weight v*μ.expect (fun y => if flip=true then rawNorm hn D y v else rawNorm hn D v y)) d := by
    by_cases hv : v∈injLabellings (ZMod p) (halfGraph k)
    · have a := h.2 v hv flip
      have changeRow : μ.expect (fun y => if flip=true then rawNorm hn D y v else rawNorm hn D v y)=
          μ.expect (fun y => (if flip=true then channelH D y v else channelH D v y)/kmass μ (channelH D)) := by
        cases flip <;> rfl
      rw [changeRow]
      exact ⟨mul_le_mul_of_nonneg_left a.1 (μ.nonneg _),mul_le_mul_of_nonneg_left a.2 (μ.nonneg _)⟩
    · have zero : μ.weight v=0 := by change (if _ then _ else _)=_; rw [ite_eq_right hv]
      simp [Within,zero]
  exact ⟨applyRow _ _ o false,applyRow _ _ n false,applyRow _ _ n true⟩

private theorem compare_weights {base old new a b : ℝ} (ha : 0<a) (hb : 0<b) (hn : 0≤new)
    (o : Within base old a) (n : Within base new b) : |old-new|≤((a*b)⁻¹-1)*new := by
  let q := (a*b)⁻¹
  have pos := inv_pos.mpr (mul_pos ha hb)
  have bn : base≤new*b⁻¹ := by rw [←div_eq_mul_inv,le_div_iff₀ hb]; exact n.1
  have bo : base≤old*a⁻¹ := by rw [←div_eq_mul_inv,le_div_iff₀ ha]; exact o.1
  have upper : old≤q*new := o.2.trans ((mul_le_mul_of_nonneg_right bn (inv_nonneg.mpr ha.le)).trans_eq (by dsimp [q]; rw [mul_inv_rev]; ring))
  have lower : new≤q*old := n.2.trans ((mul_le_mul_of_nonneg_right bo (inv_nonneg.mpr hb.le)).trans_eq (by dsimp [q]; rw [mul_inv_rev]; ring))
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left (a:=q) _ pos
    nlinarith only [lower,mul_nonneg (sq_nonneg (q-1)) hn]
  · linarith only [upper]

theorem physical_deficits (hp : 2^47≤p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) (x : HalfSpace p k) :
    let ν := rawPair hn φ w hp
    let m := oldMarginal hn₂
    let U := (oldFloor p k*newFloor p k)⁻¹-1
    |m.weight x-mX ν x|≤U*mX ν x ∧ |m.weight x-mY ν x|≤U*mY ν x := by
  obtain ⟨ha,hb,b⟩ := physical_weight_bounds hp h3 w h4 hn hn₂ φ changed
  obtain ⟨o,n₁,n₂⟩ := b x
  exact ⟨compare_weights ha hb (mX_nonneg ..) o n₁,compare_weights ha hb (mY_nonneg ..) o n₂⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
