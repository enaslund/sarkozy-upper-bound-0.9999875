module

public import Supplement.PhysicalUpperSoftNinePositiveRepair
public import Sarkozy.Structured.CenteredTransport

/-! The additive correction is small on centered tests by its two separate
potentials and the raw centered operator. This yields the second-order term
in the comparison of the corrected law with the original. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.Extraction
open Sarkozy.Structured
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

noncomputable def chartForm (P : FiniteLaw (HalfSpace p k × HalfSpace p k)) (f g : (I → ZMod p) → ℝ) : ℝ :=
  P.expect (fun z => f (reader p k z.1)*g (reader p k z.2))

theorem kform_frame {X : Type*} [Fintype X] (μ : FiniteLaw X) (K : X → X → ℝ) (f g : X → ℝ) :
    kform μ μ (Function.uncurry K) f g=kernelForm μ μ K f g := by
  rw [kernelForm_apply]
  unfold kform
  apply μ.expect_congr
  intro x
  rw [←FiniteLaw.expect_const_mul]
  exact μ.expect_congr fun y => by dsimp; ring

noncomputable abbrev rawCenteredPrice (p : ℕ) (k : Fin 3) :=
  centeredPrice p k (4+(cap k false:ℝ)+(cap k true:ℝ)) (newRestPrice k) (newTraceTable k)

theorem physical_correction_effect (hp : 2^47≤p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) {C : ℝ}
    (P : CorrectedPair (rawPair hn φ w hp) (oldMarginal hn₂) C) (f g : (I → ZMod p) → ℝ)
    (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ := halfLaw hn
    |chartForm P.pair f g-kernelForm μ μ (rawNorm hn (new φ)) f g| ≤
      2*C*(rawCenteredPrice p k+marginalPrice p (newTraceTable k) (newRestPrice k))*nrm μ f*nrm μ g := by
  intro μ
  let K := rawNorm hn (new φ)
  let e := reader p k
  let ν := rawPair hn φ w hp
  obtain ⟨a,b,ha,hb,hrep⟩ := P.additive
  let A := a ∘ e.symm
  let B := b ∘ e.symm
  let H := fun x y => (1+A x+B y)*K x y
  have eq : chartForm P.pair f g=kform μ μ (Function.uncurry H) f g := by
    have reweight : chartForm P.pair f g=ν.expect (fun z => (1+a z.1+b z.2)*(f (e z.1)*g (e z.2))) := by
      unfold chartForm FiniteLaw.expect
      exact sum_congr rfl fun ⟨x,y⟩ _ => by rw [hrep]; dsimp only [ν,e]; ring
    have raw := physical_new_expect w hp hn φ (fun x y => (1+A x+B y)*(f x*g y))
    change ν.expect (fun z => (1+A (e z.1)+B (e z.2))*(f (e z.1)*g (e z.2)))=
      μ.expect (fun x => μ.expect (fun y => K x y*((1+A x+B y)*(f x*g y)))) at raw
    simp only [A,B,Function.comp_apply,Equiv.symm_apply_apply] at raw
    rw [reweight,raw]
    apply μ.expect_congr
    intro x
    exact μ.expect_congr fun y => by dsimp [H,A,B]; ring
  let K' := Function.uncurry K
  have ident : chartForm P.pair f g-kernelForm μ μ K f g=
      kform μ μ (fun z => (A z.1+B z.2)*K' z) f g := by
    rw [eq,←kform_frame,←kform_sub]
    apply kform_congr
    rintro ⟨x,y⟩
    dsimp only [K',H,Function.uncurry_apply_pair]
    ring
  have ww := weilBound_of_target w p (by omega : p≠2)
  have n := (physical_normalized_bounds hp h3 ww h4 hn φ changed).2
  have err := channel_errors hp k true
  change massError p (newTraceTable k) (newRestPrice k)≤1/500000 at err
  have den : 0<1-massError p (newTraceTable k) (newRestPrice k) := by linarith
  have zpos := den.trans_le n.1
  have mass : μ.expect (fun x => μ.expect (fun y => K' (x,y)))=1 := by
    change kmass μ K=1
    rw [kmass_eq_kernelForm,PositiveRoots.Layer.kernelForm_div_const,←kmass_eq_kernelForm,div_self zpos.ne']
  have cen (u v) (hu : μ.expect u=0) (hv : μ.expect v=0) :
      |kform μ μ (centeredKernel μ K') u v| ≤ rawCenteredPrice p k*nrm μ u*nrm μ v := by
    rw [←kform_eq_centeredKernel μ K' _ _ hu hv,kform_frame]
    exact (physical_centered_prices hp h3 ww h4 hn φ changed u v hu hv).2
  have g0 : 0 ≤ rawCenteredPrice p k := by
    have ca : 0≤(cap k false:ℝ) := by exact_mod_cast (cap_pos k false).le
    have cb : 0≤(cap k true:ℝ) := by exact_mod_cast (cap_pos k true).le
    have r := (Frame.radius hp).1
    unfold rawCenteredPrice centeredPrice
    positivity
  have c0 := (abs_nonneg _).trans (ha (fun _ => 0))
  rw [ident]
  exact centered_correction_norm μ K' mass g0 c0 cen n.2.2.1 n.2.2.2.1 A B
    (fun x => ha (e.symm x)) (fun y => hb (e.symm y)) f g hf hg

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
