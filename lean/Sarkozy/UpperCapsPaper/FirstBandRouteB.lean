module

public import Sarkozy.UpperCapsPaper.NonstarTables
public import Sarkozy.UpperCapsPaper.StarPivotChecked

/-! # The first LL20 closing bound with physical star and nonstar inputs

The root frame supplies the bound on g. The collision certificate supplies the bound
on the collision operator. The historical LL20 anchor tables follow from the finite
partition and parity sums in `nonstarAnchorTables_of_partition`.
-/

@[expose] public section

namespace Sarkozy.UpperCapsPaper.StarPivot

open Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SecondOrder Sarkozy.InfluenceGlue
open Sarkozy.Spectral Sarkozy.SpectralD.Root Sarkozy.SpectralD
open scoped InnerProductSpace

/-- The integer ceilings of the archived decimal coefficients at the exact first band. -/
private theorem first_nonstar_row : ll20Row 2 =
    ((firstBand : ℚ), 8115338984, 2190952854136268300, 456729746003245596384651) := by decide +kernel

/-- The true complex nonstar kernel at all primes from the first band is bounded by
the three historical coefficients, multiplied by r², r³ and r⁴. -/
theorem LL20_first_nonstar {p : Nat} [Fact p.Prime] (hp : firstBand ≤ p)
    (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2) (h4 : FourCycleBound p) (hA : NonstarAnchorTables)
    (hne : (injLabellings (ZMod p) LL20.G).Nonempty) :
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (LL20.halfLaw hne).weight (Cx.nsKer (p := p) LL20))‖
      ≤ (1 / Real.sqrt p) * (1271455077 / 100000) := by
  let r := 1 / Real.sqrt p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hr : 0 < r := by dsimp [r]; positivity
  have hx : 0 < (firstBand : ℝ) := by norm_num [firstBand]
  have hXp : (firstBand : ℝ) ≤ p := by exact_mod_cast hp
  have hrx : r ≤ 1 / Real.sqrt firstBand := one_div_le_one_div_of_le (Real.sqrt_pos.2 hx)
    (Real.sqrt_le_sqrt hXp)
  have hrH := hrx.trans firstBand_r_le
  have hrec := hA 2
  rw [first_nonstar_row] at hrec
  simp only [Rat.cast_natCast, Rat.cast_ofNat] at hrec
  let x : UpperReference.Box (firstBand : ℝ) := ⟨r, hr, hrx⟩
  have hcoeff : nonstarPoly 8115338984 2190952854136268300 456729746003245596384651 x
      ≤ (1271455077 / 100000 : ℝ) := by
    change 8115338984*r + 2190952854136268300*r^2 + 456729746003245596384651*r^3 ≤ _
    calc _ ≤ 8115338984*(rHi:ℝ) + 2190952854136268300*(rHi:ℝ)^2 +
          456729746003245596384651*(rHi:ℝ)^3 := by gcongr
         _ ≤ _ := by norm_num [rHi]
  refine (ContinuousLinearMap.opNorm_le_bound _ ?_ (hrec.routeB_norm (by norm_num) (by norm_num)
    (by norm_num) hW hp2 h4 hXp x (by simp [x,r]) hne)).trans ?_
  · exact mul_nonneg hr.le ((nonstarPoly_admissible (by norm_num) (by norm_num) (by norm_num)).2 x)
  · exact mul_le_mul_of_nonneg_left hcoeff hr.le

/-- Scalar arithmetic in the normalization of the actual operators and the actual star.
The positive denominator bounds are retained in the conclusion. -/
private theorem first_cap_physical_inputs {r M z N C g : ℝ} (hr : 0 < r) (ht : r ≤ (rHi : ℝ))
    (hM₀ : 0 ≤ M) (hN₀ : 0 ≤ N) (hC₀ : 0 ≤ C)
    (hM : M ≤ r*(312682963/100000)) (hz : z ≤ r^2*2359270230)
    (hN : N ≤ r*(1271455077/100000)) (hC : C ≤ r*(18594798/1000000))
    (hg : g ≤ 12846887531/1000000) :
    0 < 1-2*z-N-C ∧ 0 < 1-g*r ∧
      ((M+N+C)/(r*(1-2*z-N-C)))^2 / (1-g*r) < 252265000 := by
  have ht0 := hr.le.trans ht
  have hden : 99903462 / 10^8 ≤ 1-2*z-N-C := by
    calc
      _ ≤ 1 - 2*((rHi:ℝ)^2*2359270230) - (rHi:ℝ)*(1271455077/100000) -
        (rHi:ℝ)*(18594798/1000000) := by norm_num [rHi]
      _ ≤ 1 - 2*(r^2*2359270230) - r*(1271455077/100000) - r*(18594798/1000000) := by gcongr
      _ ≤ _ := by linarith
  have hlast : 99905193 / 10^8 ≤ 1-g*r := by
    calc _ ≤ 1 - (12846887531/1000000 : ℝ) * (rHi:ℝ) := by norm_num [rHi]
         _ ≤ _ := by gcongr
  have hf : 0 < 1-2*z-N-C := by linarith
  have hl : 0 < 1-g*r := by linarith
  have hfrac : (M+N+C)/(r*(1-2*z-N-C)) ≤ 15875302/1000 := by
    apply (div_le_iff₀ (mul_pos hr hf)).2
    calc
      _ ≤ r * (312682963/100000 + 1271455077/100000 + 18594798/1000000) := by linarith
      _ ≤ r * ((15875302/1000)*(99903462/10^8)) := by gcongr; norm_num
      _ ≤ r * ((15875302/1000)*(1-2*z-N-C)) := by gcongr
      _ = _ := by ring
  refine ⟨hf, hl, (div_lt_iff₀ hl).2 ?_⟩
  have hsq := pow_le_pow_left₀ (div_nonneg (by positivity) (mul_pos hr hf).le) hfrac 2
  linarith

/-- The direct-star first-band expression using the centred norm, the absolute
mean and the true complex nonstar and coincidence operator norms. The collision
and frame bounds remain separate inputs. -/
theorem LL20_first_physical_cap {p : Nat} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p % 4 = 3)
    (hW : Target.Weil) (hMR : Target.MovingRoot) (h4 : FourCycleBound p) (hA : NonstarAnchorTables)
    (hne : (injLabellings (ZMod p) LL20.G).Nonempty)
    (he : ∀ i, graphCountError (p := p) LL20.halfGraph i < 1) (g : ℝ)
    (hG : g ≤ 12846887531/1000000)
    (hC : ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (LL20.halfLaw hne).weight
      (Cx.collKer (p := p) LL20))‖ ≤ (1 / Real.sqrt p)*(18594798/1000000)) :
    let r := 1 / Real.sqrt p
    let N := ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (LL20.halfLaw hne).weight
      (Cx.nsKer (p := p) LL20))‖
    let C := ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (LL20.halfLaw hne).weight
      (Cx.collKer (p := p) LL20))‖
    let W := weilBound_of_target hW p (by omega : p ≠ 2)
    let L := graphPinned W LL20.halfGraph (LL20.half_nonempty hne) he
    let e := l2Map (pinnedLaw L) (fun _ => 1)
    let H := l2Map (pinnedLaw L) (starFunction LL20.Nset (starCoef (p := p) LL20))
    let M := ‖H - ⟪e,H⟫_ℝ • e‖
    let z := ‖⟪e,H⟫_ℝ‖
    0 < 1-2*z-N-C ∧ 0 < 1-g*r ∧
      ((M+N+C)/(r*(1-2*z-N-C)))^2 / (1-g*r) < 252265000 := by
  have hp2 : p ≠ 2 := by omega
  have hs := LL20_first_star hp hp3 hW hMR (LL20.half_nonempty hne) he
  have hn := LL20_first_nonstar hp (weilBound_of_target hW p hp2) hp2 h4 hA hne
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hr : 0 < 1 / Real.sqrt p := by positivity
  have hx : (0 : ℝ) < firstBand := by norm_num [firstBand]
  have ht : (1 / Real.sqrt p) ≤ (rHi : ℝ) := (one_div_le_one_div_of_le (Real.sqrt_pos.2 hx)
    (Real.sqrt_le_sqrt (by exact_mod_cast hp))).trans firstBand_r_le
  exact first_cap_physical_inputs hr ht (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hs.1 hs.2 hn hC hG

end Sarkozy.UpperCapsPaper.StarPivot
