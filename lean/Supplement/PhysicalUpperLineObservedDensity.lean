module

public import Supplement.PhysicalUpperLinePinnedDensity
public import Sarkozy.TailCorr.InjCount

/-! On the six emitted CL coordinates the two-layer graph marginal has
density in [0.99954,1.00047] on the injective tuples relative to six
independent uniform residues. Its density on repeated tuples is zero. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]
abbrev Y (p : ℕ) := ZMod 6→ZMod p
def read (x : V→ZMod p) (j : ZMod 6) := x (take j)
def lift (y : Y p) (v : V) := y v.2.1
def injectives (p : ℕ) [NeZero p] : Finset (Y p) := univ.filter Function.Injective
variable (hn : (injLabellings (ZMod p) G).Nonempty)
noncomputable abbrev marginal := (graphLaw G hn).map read
noncomputable def density (y : Y p) := (p:ℝ)^6*(marginal hn).weight y

omit [Fact p.Prime] in
private theorem reads : ReadsSet pins (read (p:=p)) lift := by
  intro x y
  constructor
  · intro h v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact congrFun h j
  · intro h
    funext j
    exact h (take j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩)

private theorem feasible (y : Y p) : Feasible (ZMod p) G pins (lift y) ↔ Function.Injective y := by
  constructor
  · intro h i j e
    exact congrArg (fun v : V=>v.2.1) (h.1 (take i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      (take j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩) e)
  · refine fun hi=>⟨?_,?_⟩
    · rintro u hu v hv e
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact congrArg take (hi e)
    · rintro ⟨u,v⟩ he hu hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact False.elim ((by decide +kernel : ∀ i j,(take i,take j)∉G.E) i j he)

theorem off (y : Y p) (hy : ¬Function.Injective y) : (marginal hn).weight y=0 := by
  rw [marginal,graphLaw_map_weight_extCount G hn reads]
  have e : extCount G pins (lift y)=0 := by
    by_contra h
    exact hy ((feasible y).mp (feasible_of_extCount_ne_zero G h))
  rw [e,Nat.cast_zero,zero_div]

private theorem ratio (hp : 2^47≤p) (w : WeilBound (ZMod p)) (x y : Y p)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (marginal hn).weight x≤(100046/100000)*(marginal hn).weight y := by
  simp only [marginal,graphLaw_map_weight_extCount G hn reads,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact completion hp w (lift x) (lift y) ((feasible x).mpr hx) ((feasible y).mpr hy)

theorem count : (injectives p).card=p.descFactorial 6 := by
  have e := Sarkozy.TailCorr.card_avoid (Q:=ZMod 6) (∅ : Finset (ZMod p))
  simpa [injectives,ZMod.card] using e

private theorem injective_mass (hp : 2^47≤p) :
    ((999999/1000000)*(p:ℝ)^6≤((injectives p).card:ℝ)) ∧ ((injectives p).card:ℝ)≤(p:ℝ)^6 := by
  rw [count]
  have hN := Nat.pow_sub_le_descFactorial p 6
  have hP : p+1-6=p-5 := by omega
  rw [hP] at hN
  have hl : ((p:ℝ)-5)^6 ≤ (p.descFactorial 6:ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_sub (show 5≤p by omega),Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr hN
  have hpR : (2:ℝ)^47≤p := by exact_mod_cast hp
  have h : ((99999999/100000000)*(p:ℝ))^6≤((p:ℝ)-5)^6 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 6
  rw [mul_pow] at h
  exact ⟨(mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans (h.trans hl),by exact_mod_cast Nat.descFactorial_le_pow p 6⟩

theorem density_bounds (hp : 2^47≤p) (w : WeilBound (ZMod p)) (x : Y p) (hx : Function.Injective x) :
    99954/100000≤density hn x ∧ density hn x≤100047/100000 := by
  classical
  let I := injectives p
  let m := marginal hn
  have tot : ∑ y∈I,m.weight y=1 := by
    rw [←m.total]
    exact sum_subset (subset_univ _) fun y _ hy=>off hn y (fun h=>hy (mem_filter.mpr ⟨mem_univ _,h⟩))
  have upper := sum_le_sum (s:=I) (fun y hy=>ratio hn hp w x y hx (mem_filter.mp hy).2)
  have lower := sum_le_sum (s:=I) (fun y hy=>ratio hn hp w y x (mem_filter.mp hy).2 hx)
  change (∑_∈I,m.weight x)≤∑ y∈I,(100046/100000)*m.weight y at upper
  change (∑y∈I,m.weight y)≤∑_∈I,(100046/100000)*m.weight x at lower
  rw [←mul_sum,tot,mul_one,sum_const,nsmul_eq_mul] at upper
  rw [tot,sum_const,nsmul_eq_mul] at lower
  obtain ⟨hl,hu⟩ := injective_mass hp
  change 99954/100000≤(p:ℝ)^6*m.weight x ∧ (p:ℝ)^6*m.weight x≤100047/100000
  have a := mul_le_mul_of_nonneg_right hl (m.nonneg x)
  have b := mul_le_mul_of_nonneg_right hu (m.nonneg x)
  change ((injectives p).card:ℝ)*m.weight x≤_ at upper
  change 1≤((injectives p).card:ℝ)*(_*m.weight x) at lower
  constructor <;> linarith only [a,b,lower,upper]

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
