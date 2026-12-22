module

public import Supplement.PhysicalUpperSoftNineWeights

/-! Transfer centered forms in the common frame to the two actual marginal
norms, retaining the finer price on translation-invariant functions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.UpperComparison Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

private theorem frame_expect (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
    (f : (I → ZMod p) → ℝ) : (halfLaw hn).expect f=(graphLaw _ hn).expect (f ∘ reader p k) := by
  rw [←chart_law hn,FiniteLaw.expect_map]
  rfl

noncomputable abbrev pull (f : HalfSpace p k → ℝ) := f ∘ (reader p k).symm

theorem frame_norm (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (f : HalfSpace p k → ℝ) :
    nrm (halfLaw hn) (pull f)=nrm (graphLaw _ hn) f := by
  unfold nrm ip
  rw [frame_expect]
  congr 1
  exact (graphLaw _ hn).expect_congr fun x => by simp only [Function.comp_apply,pull,Equiv.symm_apply_apply]

theorem dominated_norm {X : Type*} [Fintype X] (P Q : FiniteLaw X) {d : ℝ} (hd : 0<d)
    (h : ∀ x,P.weight x*d≤Q.weight x) (f : X → ℝ) : nrm P f≤Real.sqrt d⁻¹*nrm Q f := by
  unfold nrm ip
  rw [←Real.sqrt_mul (inv_nonneg.mpr hd.le)]
  apply Real.sqrt_le_sqrt
  unfold FiniteLaw.expect
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have b : P.weight x≤Q.weight x*d⁻¹ := by rw [←div_eq_mul_inv,le_div_iff₀ hd]; exact h x
  exact (mul_le_mul_of_nonneg_right b (mul_self_nonneg _)).trans_eq (by ring)

theorem density_ip (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
    (P : FiniteLaw (HalfSpace p k)) (r : (I → ZMod p) → ℝ)
    (hP : ∀ x,P.weight x=(halfLaw hn).weight (reader p k x)*r (reader p k x))
    (f : HalfSpace p k → ℝ) : ip (halfLaw hn) (pull f) r=P.expect f := by
  unfold ip FiniteLaw.expect
  rw [←(reader p k).sum_comp (fun v => (halfLaw hn).weight v*(pull f v*r v))]
  exact sum_congr rfl fun x _ => by simp only [hP,pull,Function.comp_apply,Equiv.symm_apply_apply]; ring

private theorem joint_form (w : Target.Weil) (hp : 2^47≤p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k)) (f g : HalfSpace p k → ℝ) :
    (rawPair hn φ w hp).expect (fun z => f z.1*g z.2)=
      kernelForm (halfLaw hn) (halfLaw hn) (rawNorm hn (new φ)) (pull f) (pull g) := by
  let μ := halfLaw hn
  let K := rawNorm hn (new φ)
  have b := physical_new_expect w hp hn φ (fun u v => pull f u*pull g v)
  change (rawPair hn φ w hp).expect (fun z => pull f (reader p k z.1)*pull g (reader p k z.2))=
    μ.expect (fun u => μ.expect (fun v => K u v*(pull f u*pull g v))) at b
  simp only [pull,Function.comp_apply,Equiv.symm_apply_apply] at b
  rw [b,kernelForm_apply]
  apply μ.expect_congr
  intro u
  rw [←FiniteLaw.expect_const_mul]
  exact μ.expect_congr fun v => by dsimp [pull,K]; ring

noncomputable def invPrice (p : ℕ) (k : Fin 3) :=
  let n := newRestPrice k
  let cs := newTraceTable k
  (newFloor p k)⁻¹*((n/p:ℝ)/(1-massError p cs n)+(marginalPrice p cs n)^2)

noncomputable def fullPrice (p : ℕ) (k : Fin 3) :=
  let n := newRestPrice k
  let cs := newTraceTable k
  (newFloor p k)⁻¹*(centeredPrice p k (4+(cap k false:ℝ)+(cap k true:ℝ)) n cs+(marginalPrice p cs n)^2)

theorem physical_new_correlation (hp : 2^47≤p) (h3 : p%4=3) (w : Target.Weil) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (hn₂ : (injLabellings (ZMod p) (G k (Fin 2))).Nonempty)
    (φ : Pat (st k)) (changed : upperFate (ordinary (st k) φ)=.changed) (f g : HalfSpace p k → ℝ)
    (hf : (margX (rawPair hn φ w hp)).expect f=0) (hg : (margY (rawPair hn φ w hp)).expect g=0) :
    let ν := rawPair hn φ w hp
    |ν.expect (fun z => f z.1*g z.2)|≤ fullPrice p k*nrm (margX ν) f*nrm (margY ν) g ∧
    (ShiftInvariant (pull f) → ShiftInvariant (pull g) →
    |ν.expect (fun z => f z.1*g z.2)|≤ invPrice p k*nrm (margX ν) f*nrm (margY ν) g) := by
  let ν := rawPair hn φ w hp
  let μ := halfLaw hn
  let K := rawNorm hn (new φ)
  have weights := new_chart_weights w hp hn φ
  have fm : ip μ (pull f) (rowFun μ K)=0 :=
    (density_ip hn (margX ν) _ (fun x => (weights x).1) f).trans hf
  have gm : ip μ (rowFun μ (fun v u => K u v)) (pull g)=0 :=
    (ip_comm _ _ _).trans ((density_ip hn (margY ν) _ (fun x => (weights x).2) g).trans hg)
  have forms := (physical_recentered_prices hp h3 (weilBound_of_target w p (by omega)) h4 hn φ changed).2 (pull f) (pull g) ⟨fm,gm⟩
  obtain ⟨_,d,bounds⟩ := physical_weight_bounds hp h3 w h4 hn hn₂ φ changed
  have a := dominated_norm (graphLaw _ hn) (margX ν) d (fun x => (bounds x).2.1.1) f
  have b := dominated_norm (graphLaw _ hn) (margY ν) d (fun x => (bounds x).2.2.1) g
  rw [←frame_norm hn f] at a
  rw [←frame_norm hn g] at b
  have promote {c : ℝ} (cost : 0≤c) (ub : |kernelForm μ μ K (pull f) (pull g)|≤c*nrm μ (pull f)*nrm μ (pull g)) :
      |ν.expect (fun z => f z.1*g z.2)|≤(newFloor p k)⁻¹*c*nrm (margX ν) f*nrm (margY ν) g := by
    rw [joint_form w hp hn φ]
    have double := mul_le_mul a b (nrm_nonneg ..) (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg ..))
    have h := mul_le_mul_of_nonneg_left double cost
    have s := Real.sq_sqrt (inv_nonneg.mpr d.le)
    nlinarith only [ub,h,congrArg (fun v : ℝ => c*nrm (margX ν) f*nrm (margY ν) g*v) s]
  have err := channel_errors hp k true
  change massError p (newTraceTable k) (newRestPrice k)≤1/500000 at err
  have pos : 0<1-massError p (newTraceTable k) (newRestPrice k) := by linarith
  have r := (Frame.radius hp).1
  have ca : 0≤(cap k false:ℝ) := by exact_mod_cast (cap_pos k false).le
  have cb : 0≤(cap k true:ℝ) := by exact_mod_cast (cap_pos k true).le
  exact ⟨promote (by unfold centeredPrice; positivity) forms.1,fun i j => promote (by positivity) (forms.2 i j)⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
