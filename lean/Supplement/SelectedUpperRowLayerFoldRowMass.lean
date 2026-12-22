module

public import Supplement.SelectedUpperRowLayerFoldBoxCounts
public import Sarkozy.JointRows.UniformIndicator

/-! Pointwise mass of an actual normalized cross indicator relative to the
strict six-site law. Its middle pins are retained when the exterior is counted. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.Peyre
open LayerCycles (Y M prev next)
open Exterior (Sign fixed augmented)
variable {p : ℕ} [Fact p.Prime]

theorem two_pins (b : Y p) (hb : Function.Injective (fun i : I=>b i.1 i.2)) (j : Fin 6) :
    pinCount (pins b) j = 2 := by
  have ne : before b j≠after b j := fun e=>
    (by decide : ∀ i : Fin 3,prev i≠next i) _ (congrArg Prod.snd
      (@hb ((order.symm j).1,prev (order.symm j).2) ((order.symm j).1,next (order.symm j).2) e))
  have roots : pinRoots (pins b) j={before b j,after b j} := by
    ext v
    simp only [pinRoots,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    by_cases l : v=before b j <;> by_cases r : v=after b j <;> simp_all [pins]
  rw [pinCount,roots,card_pair ne]

omit [Fact p.Prime] in
private theorem unit_scale (p k : ℕ) (hk : k≤3) :
    (2:ℝ)^(6*k)*Exterior.unit p (2+k)^6 = Exterior.unit p 2^6 := by
  interval_cases k <;> norm_num [Exterior.unit] <;> ring

omit [Fact p.Prime] in
private theorem scalar (hp : 10^14≤p) :
    let e := Exterior.error p
    (1+e)^6 ≤ (1+1500*(√(p:ℝ))⁻¹)*(1-e)^6 := by
  let r := (√(p:ℝ))⁻¹
  have r0 : 0≤r := by positivity
  have r1 := RowFoldE.inv_sqrt_le hp
  change r≤1/10000000 at r1
  have a := one_add_pow_le (show 0≤81*r by positivity) 6 (by push_cast;linarith only [r1])
  have b := one_add_mul_le_pow (show -2≤-(81*r) by linarith only [r1]) 6
  norm_num only [Nat.cast_ofNat,←sub_eq_add_neg] at a b
  change (1+81*r)^6 ≤ (1+1500*r)*(1-81*r)^6
  have h := mul_le_mul_of_nonneg_left b (show 0≤1+1500*r by positivity)
  nlinarith only [a,h,mul_le_mul_of_nonneg_right r1 r0,r0]

theorem row_count (M : Finset (ZMod p)) (pin : Exterior.Pins p) (hm : ∀ i v,pin i v≠0→v∈M)
    (s : Sign) (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) (μ : FiniteLaw (Flat p))
    (wt : ∀ x,μ.weight x=if x∈pinLab M pin then ((pinLab M pin).card:ℝ)⁻¹ else 0)
    (x : Flat p) (hx : x∈pinLab M pin) :
    kone μ (Coll.rawKer s) x = (2:ℝ)^(Coll.pairSet s).card *
      ((pinLab (fixed M x) (augmented M pin x s)).card:ℝ)/(pinLab M pin).card := by
  classical
  change μ.expect (fun y=>Coll.rawKer s x y)=_
  simp_rw [Coll.rawKer_indicator s hs]
  rw [Coll.uniform_indicator_sum _ _ wt]
  have eq : ((pinLab M pin).filter (Coll.Compatible s x)) = pinLab (fixed M x) (augmented M pin x s) := by
    ext y; rw [mem_filter,Exterior.mem hx hm]
  rw [eq]
  ring

theorem row_mass (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (fun i : I=>b i.1 i.2)) (s : Sign)
    (hs : ∀ i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) {k : ℕ} (hk : k≤3)
    (edges : (Coll.pairSet s).card=6*k) (degree : ∀ j,(pinNY s j).card=k)
    (x : Flat p) (hx : (flatRef hp h3 W b hb).weight x≠0) :
    |kone (flatRef hp h3 W b hb) (Coll.rawKer s) x-1| ≤ 1500*(√(p:ℝ))⁻¹ := by
  let A := pinLab (M b) (pins b)
  let D := pinLab (fixed (M b) x) (augmented (M b) (pins b) x s)
  let B := Exterior.unit p 2^6
  let a := (1-Exterior.error p)^6
  let d := (1+Exterior.error p)^6
  let r := (√(p:ℝ))⁻¹
  have mem : x∈A := by by_contra n; exact hx (by rw [flat_weight hp h3 W b hb]; exact ite_eq_right n)
  have base := Exterior.strict_counts hp W (M b) ((middle_card b).trans (by decide))
    (pins b) (pin_signs b) (pin_mem b) (two_pins b hb) (by decide)
  have top := Exterior.strict_counts hp W (fixed (M b) x) (Exterior.fixed_card (middle_card b) x)
    (augmented (M b) (pins b) x s) (Exterior.augmented_signs mem (pin_signs b) s hs)
    (Exterior.augmented_mem s) (fun j=>by rw [Exterior.count mem (pin_mem b),two_pins b hb,degree j]) (by omega : 2+k≤5)
  simp only [mul_pow] at base top
  change B*a ≤ (A.card:ℝ) ∧ (A.card:ℝ)≤B*d at base
  have B0 : 0≤B := by unfold B Exterior.unit; positivity
  have pay := mul_le_mul_of_nonneg_left (scalar hp) B0
  change B*d≤B*((1+1500*r)*a) at pay
  have t1 := mul_le_mul_of_nonneg_left top.1 (show 0≤(2:ℝ)^(6*k) by positivity)
  have t2 := mul_le_mul_of_nonneg_left top.2 (show 0≤(2:ℝ)^(6*k) by positivity)
  rw [←mul_assoc,unit_scale p k hk] at t1
  rw [←mul_assoc,unit_scale p k hk] at t2
  change B*a ≤ (2:ℝ)^(6*k)*(D.card:ℝ) at t1
  change (2:ℝ)^(6*k)*(D.card:ℝ) ≤ B*d at t2
  have pos : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,mem⟩
  have r0 : 0≤r := by positivity
  have v0 : 0≤1+1500*r := by positivity
  have div_upper := mul_le_mul_of_nonneg_left base.1 v0
  have div_lower := mul_le_mul_of_nonneg_left t1 v0
  have upper : (2:ℝ)^(6*k)*(D.card:ℝ) ≤ (1+1500*r)*A.card := by linarith only [t2,pay,div_upper]
  have lower : (A.card:ℝ) ≤ (1+1500*r)*((2:ℝ)^(6*k)*D.card) := by linarith only [base.2,pay,div_lower]
  rw [row_count _ _ (pin_mem b) _ hs _ (flat_weight hp h3 W b hb) x mem,edges,abs_le]
  change -(1500*r)≤(2:ℝ)^(6*k)*(D.card:ℝ)/A.card-1 ∧ (2:ℝ)^(6*k)*(D.card:ℝ)/A.card-1≤1500*r
  constructor
  · have h : (1+1500*r)⁻¹ ≤ (2:ℝ)^(6*k)*(D.card:ℝ)/A.card := by
      rw [le_div_iff₀ pos,inv_mul_eq_div,div_le_iff₀ (by positivity : 0<1+1500*r)]
      linarith only [lower]
    have prod : (1-1500*r)*(1+1500*r)≤1 := by nlinarith only [sq_nonneg r]
    have hi : 1-1500*r≤(1+1500*r)⁻¹ := by rw [←one_div,le_div_iff₀ (by positivity : 0<1+1500*r)]; exact prod
    linarith only [hi,h]
  · linarith only [(div_le_iff₀ pos).mpr upper]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
