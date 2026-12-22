module

public import Supplement.PhysicalUpperStrictForms
public import Sarkozy.F7Repair.Law

/-! Recenter the strict SS comparison at the two actual marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Finset Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Structured Sarkozy.Cuts

private theorem norm_dom {X : Type} [Fintype X] (μ ν : FiniteLaw X) {R : ℝ} (hR : 0≤R)
    (hw : ∀ x, μ.weight x≤R*ν.weight x) (f : X → ℝ) : nrm μ f ≤ √R*nrm ν f := by
  unfold nrm ip
  rw [←Real.sqrt_mul hR]
  apply Real.sqrt_le_sqrt
  unfold FiniteLaw.expect
  rw [mul_sum]
  exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_right (hw x) (mul_self_nonneg (f x))).trans_eq (mul_assoc _ _ _)

/-- Transfer from centered uniform-law tests to tests centered separately at
the two marginals of the pair, with exactly one density-ratio factor. -/
private theorem recenter {X : Type} [Fintype X] (P : FiniteLaw (X × X)) (μ : FiniteLaw X)
    (dL dR : X → ℝ) {R u c : ℝ} (hR : 0≤R) (hu : 0≤u) (hc : 0≤c)
    (hl : ∀ x, μ.weight x*dL x=mX P x) (hr : ∀ y, μ.weight y*dR y=mY P y)
    (domL : ∀ x, μ.weight x≤R*mX P x) (domR : ∀ y, μ.weight y≤R*mY P y)
    (devL : ∀ x, |dL x-1|≤u) (devR : ∀ y, |dR y-1|≤u) (bound : CentredBound P μ μ c) :
    CentredBound P (margX P) (margY P) (R*(c+u^2)) := by
  let B := pairForm P Prod.fst Prod.snd
  have eL (f : X → ℝ) : (margX P).expect f = ip μ f dL := by
    unfold ip FiniteLaw.expect
    apply sum_congr rfl; intro x _
    change mX P x*f x=_
    rw [←hl]; ring
  have eR (g : X → ℝ) : (margY P).expect g = ip μ dR g := by
    unfold ip FiniteLaw.expect
    apply sum_congr rfl; intro y _
    change mY P y*g y=_
    rw [←hr]; ring
  have h11 : B (fun _=>1) (fun _=>1)=1 := by simp [B,pairForm_apply,FiniteLaw.expect_const]
  have l (f) : B f (fun _=>1)=ip μ f dL := by simp [B,pairForm_apply,expect_fst,eL]
  have r (g) : B (fun _=>1) g=ip μ dR g := by simp [B,pairForm_apply,expect_snd,eR]
  intro f g hf hg
  have e := recentering_bound μ μ B dL dR h11 l r hc
    (fun a b => bound _ _ (expect_center μ a) (expect_center μ b))
    (nrm_le_of_abs_le μ _ hu devL) (nrm_le_of_abs_le μ _ hu devR)
    ((eL f).symm.trans hf) ((eR g).symm.trans hg)
  have hprod := mul_le_mul (norm_dom μ (margX P) hR domL f) (norm_dom μ (margY P) hR domR g)
    (nrm_nonneg μ g) (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _ _))
  have cc := mul_le_mul_of_nonneg_left hprod (add_nonneg hc (sq_nonneg u))
  change |B f g|≤_
  calc _ ≤ (c+u*u)*nrm μ f*nrm μ g := e
       _ ≤ (c+u^2)*((√R*nrm (margX P) f)*(√R*nrm (margY P) g)) := by
         convert cc using 1; ring
       _ = _ := by
         calc _ = (√R)^2*(c+u^2)*nrm (margX P) f*nrm (margY P) g := by ring
              _ = _ := by rw [Real.sq_sqrt hR]

variable {p : ℕ} [Fact p.Prime] [Nonempty (Half (ZMod p))]

noncomputable def primeLaw (φ : Pattern) (hp : 166≤p) (h3 : p%4=3) : FiniteLaw (Half (ZMod p) × Half (ZMod p)) :=
  law φ (by rw [ZMod.ringChar_zmod_n]; omega) (by rwa [ZMod.card]) (by rwa [ZMod.card])

theorem pair_expect (φ : Pattern) (hp : 166≤p) (h3 : p%4=3) (f g : Half (ZMod p) → ℝ) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    (primeLaw φ hp h3).expect (fun z => f z.1*g z.2)=kernelForm μ μ (rawDensity φ) f g := by
  intro μ
  rw [kernelForm_apply]
  unfold FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  change (∑ y, (primeLaw φ hp h3).weight (x,y)*(f x*g y)) = μ.weight x*(f x*∑ y,μ.weight y*(rawDensity φ x y*g y))
  rw [←mul_assoc,mul_sum]
  apply sum_congr rfl; intro y _
  change pairWeight φ x y*(f x*g y)=_
  rw [←raw_pair_weight]
  dsimp only [μ]; ring

private theorem scalar_ratios {R u t : ℝ} (h : R=1+u) (hu : 0≤u) (ht : R⁻¹≤t ∧ t≤R) :
    |t-1|≤u ∧ 1≤R*t ∧ |1-t|≤u*t := by
  have hR : 0<R := by linarith
  have hd : 1≤R*t := by have := (div_le_iff₀ hR).mp (show 1/R≤t by simpa only [one_div] using ht.1); linarith
  have ht₀ := (inv_pos.mpr hR).le.trans ht.1
  have one : 1-u ≤ t := by
    apply LE.le.trans _ ht.1
    rw [←one_div,le_div_iff₀ hR,h]; nlinarith [sq_nonneg u]
  have mid : t-1≤u*t := by
    by_cases hh : t≤1
    · linarith [mul_nonneg hu ht₀]
    · nlinarith only [ht.2,h,mul_nonneg hu (show 0≤t-1 by linarith)]
  rw [h] at hd
  exact ⟨abs_le.mpr ⟨by linarith,by linarith [ht.2]⟩,by rwa [h],
    abs_le.mpr ⟨by linarith,by nlinarith⟩⟩

/-- Pointwise density facts in both directions, for the raw physical law. -/
theorem densities (φ : Pattern) (hp : 166≤p) (h3 : p%4=3) (side : Bool) (x : Half (ZMod p)) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    let m := marginalWeight side φ x
    let d := marginalDensity side φ x
    let u := 13/(p:ℝ)
    μ.weight x*d=m ∧ |d-1|≤u ∧ μ.weight x≤(1+u)*m ∧ |μ.weight x-m|≤u*m := by
  intro μ m d u
  have ht := marginal_density_bounds side φ x (by rw [ZMod.ringChar_zmod_n]; omega) (by rwa [ZMod.card]) (by rw [ZMod.card]; omega)
  rw [ZMod.card] at ht
  have ⟨hdev,hdom,hrel⟩ := scalar_ratios (u:=u) rfl (by dsimp [u]; positivity) ht
  have hd : μ.weight x*d=m := by
    change (Fintype.card (Half (ZMod p)):ℝ)⁻¹*((Fintype.card (Half (ZMod p)):ℝ)*m)=m
    rw [←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]
  have h₁ := mul_le_mul_of_nonneg_left hdom (μ.nonneg x)
  have h₂ := mul_le_mul_of_nonneg_left hrel (μ.nonneg x)
  refine ⟨hd,hdev,?_,?_⟩
  · rw [mul_one,mul_left_comm,hd] at h₁; exact h₁
  · rw [←abs_of_nonneg (μ.nonneg x),←abs_mul] at h₂
    rw [mul_sub,mul_one,abs_of_nonneg (μ.nonneg x),hd,mul_left_comm,hd] at h₂
    exact h₂

omit [Fact p.Prime] [Nonempty (Half (ZMod p))] in
theorem r_square : ((√(p:ℝ))⁻¹)^2=1/(p:ℝ) := by rw [inv_pow,Real.sq_sqrt (by positivity),one_div]

omit [Fact p.Prime] [Nonempty (Half (ZMod p))] in
/-- The truncation error certified by the physical decomposition is dominated
by the published SS remainder at every upper prime. -/
theorem remainder_lower (hp : 166≤p) :
    294/(p:ℝ) ≤ Prices.remainderRate (√(p:ℝ))⁻¹*((√(p:ℝ))⁻¹)^2 := by
  have h : (166:ℝ)≤p := by exact_mod_cast hp
  have hp₀ : (0:ℝ)<p := by linarith
  rw [Prices.remainderRate,r_square]
  have one : 8*(1/(p:ℝ))<1 := by rw [←div_eq_mul_one_div,div_lt_one hp₀]; linarith
  have hpos : 0 < 1-8*(1/(p:ℝ)) := by linarith
  have hsmall : (1-8*(1/(p:ℝ)))^2 ≤ 1 := by
    have ht : 1-8*(1/(p:ℝ)) ≤ 1 := by linarith [one_div_nonneg.mpr hp₀.le]
    exact (pow_le_pow_left₀ hpos.le ht 2).trans_eq (by norm_num)
  have hcost : (102:ℝ)≤102/(1-8*(1/(p:ℝ)))^2 := (le_div_iff₀ (pow_pos hpos 2)).mpr (by linarith)
  rw [div_eq_mul_one_div (294:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem paper_forms (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) (f g : Half (ZMod p) → ℝ)
    (hf : (FiniteLaw.uniform _).expect f=0) (hg : (FiniteLaw.uniform _).expect g=0) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    let T := kernelForm μ μ (rawDensity φ)
    let r := (√(p:ℝ))⁻¹
    let v := (Prices.leading r*r/2+Prices.remainderRate r*r^2)/Prices.mass r*(nrm μ f*nrm μ g)
    |(T f g+T g f)/2| ≤ v ∧ |(T f g-T g f)/2| ≤ v ∧
      |T f g| ≤ Prices.fullRate r*r*nrm μ f*nrm μ g := by
  intro μ T r v
  have raw := raw_forms (by omega) h3 φ f g hf hg
  have mz := paper_normalizer φ (by omega : 166≤p) h3
  have m₀ := (Prices.physical_gates p hp).1
  have r₀ : 0≤r := by dsimp [r]; positivity
  have L₀ : 0≤Prices.leading r := by dsimp [Prices.leading]; positivity
  have n₀ := mul_nonneg (nrm_nonneg μ f) (nrm_nonneg μ g)
  have lift (a : ℝ) (ha : 0≤a) :
      (a+294/(p:ℝ))/normalizer p φ*(nrm μ f*nrm μ g) ≤
      (a+Prices.remainderRate r*r^2)/Prices.mass r*(nrm μ f*nrm μ g) := by
    apply mul_le_mul_of_nonneg_right _ n₀
    exact (div_le_div_of_nonneg_left (by positivity) m₀ mz).trans
      (div_le_div_of_nonneg_right (add_le_add_right (remainder_lower (by omega)) a) m₀.le)
  have sm := lift (Prices.leading r*r/2) (by positivity)
  have fl := lift (2*(Prices.leading r*r/2)) (by positivity)
  refine ⟨raw.1.trans sm,raw.2.1.trans sm,(raw.2.2.trans fl).trans_eq ?_⟩
  dsimp only [Prices.fullRate]; ring

theorem centered_correlation (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) :
    let P := primeLaw φ (by omega : 166≤p) h3
    CentredBound P (margX P) (margY P) (Prices.contraction (√(p:ℝ))⁻¹) := by
  intro P
  let μ := FiniteLaw.uniform (Half (ZMod p))
  let r := (√(p:ℝ))⁻¹
  let u : ℝ := 13/(p:ℝ)
  let c := Prices.fullRate r*r
  have r₀ : 0≤r := by dsimp [r]; positivity
  have m₀ := (Prices.physical_gates p hp).1
  have c₀ : 0≤c := by
    dsimp only [c,Prices.fullRate,Prices.leading,Prices.remainderRate]; positivity
  have hX (x) : mX P x=marginalWeight true φ x := sum_pair_row φ x
  have hY (y) : mY P y=marginalWeight false φ y := sum_pair_column φ y
  have hl (x) := densities φ (by omega : 166≤p) h3 true x
  have hr (x) := densities φ (by omega : 166≤p) h3 false x
  have h := recenter P μ (marginalDensity true φ) (marginalDensity false φ) (R:=1+u) (u:=u)
    (c:=c) (by dsimp [u]; positivity) (by dsimp [u]; positivity) c₀
    (fun x => (hl x).1.trans (hX x).symm) (fun x => (hr x).1.trans (hY x).symm)
    (fun x => (hX x).symm ▸ (hl x).2.2.1) (fun x => (hY x).symm ▸ (hr x).2.2.1)
    (fun x => (hl x).2.1) (fun x => (hr x).2.1) (fun f g hf hg => by
      rw [pair_expect]; exact (paper_forms φ hp h3 f g hf hg).2.2)
  convert h using 1
  dsimp [Prices.contraction,Prices.ratio,c,u,r]; rw [r_square]; ring

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
