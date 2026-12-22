module

public import Supplement.PhysicalUpperLineObserved
public import Supplement.PhysicalUpperSoftNineTensor

/-! Prime LC prices on the observed six-label pair, using the actual
marginals for both pair laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineConstant
open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts Sarkozy.SpectralC
open Sarkozy.F7Repair Sarkozy.Extraction Nine.Soft.Stars.Insertion
variable {p : ℕ} [Fact p.Prime] (hn : (injLabellings (ZMod p) G).Nonempty)

theorem marginal_norm (f : Y p → ℝ) : nrm (graphLaw G hn) (f ∘ obs 0)=nrm (marginal hn) f := by
  unfold nrm Recentering.ip marginal
  rw [FiniteLaw.expect_map];rfl

theorem new_signed (hp : 2^47≤p) (h3 : p%4=3) (f g : Y p → ℝ)
    (hf : (marginal hn).expect f=0) (hg : (marginal hn).expect g=0) :
    let a := form (repl hn h3) f g
    let b := form (repl hn h3) g f
    let C := ((50001/100000)*rp p)*nrm (marginal hn) f*nrm (marginal hn) g
    |(a+b)/2|≤C ∧ |(a-b)/2|≤C := by
  rw [marginal,FiniteLaw.expect_map] at hf hg
  have h := prime_signed hn hp h3 (f ∘ obs 0) (g ∘ obs 0) hf hg
  dsimp only at h ⊢
  rw [marginal_norm,marginal_norm] at h
  have eq (u v : Y p → ℝ) : form (repl hn h3) u v=
      (pairLaw hn h3).expect (fun z => (u ∘ obs 0) z.1*(v ∘ obs 0) z.2) := FiniteLaw.expect_map ..
  rw [eq,eq];exact h

def price (skew : Bool) : ℚ := if skew then 5012/10000 else 581/1000

theorem new_norm (hp : 2^47≤p) (h3 : p%4=3) (f g : Y p → ℝ)
    (hf : (marginal hn).expect f=0) (hg : (marginal hn).expect g=0) :
    |form (repl hn h3) f g|≤2*rp p*nrm (marginal hn) f*nrm (marginal hn) g := by
  have h := new_signed hn hp h3 f g hf hg
  dsimp only at h
  have v := mul_nonneg (mul_nonneg (show 0≤rp p from inv_nonneg.mpr (Real.sqrt_nonneg _))
    (show 0≤nrm (marginal hn) f from Real.sqrt_nonneg _)) (show 0≤nrm (marginal hn) g from Real.sqrt_nonneg _)
  apply abs_le.mpr
  constructor <;> nlinarith only [(abs_le.mp h.1).1,(abs_le.mp h.1).2,(abs_le.mp h.2).1,(abs_le.mp h.2).2,v]

variable (he : (injLabellings (ZMod p) UpperPrime.EL.D.G).Nonempty)
include he in
theorem change_prime (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : FourCycleBound p)
    (f g : Y p → ℝ) (hf : (marginal hn).expect f=0) (hg : (marginal hn).expect g=0) (skew : Bool) :
    let a := form (repl hn h3) f g
    let b := form (repl hn h3) g f
    let o := form (orig hn) f g
    |(1/2)*a+(if skew then -(1/2) else 1/2)*b-(if skew then 0 else 1)*o| ≤
      (price skew:ℝ)*rp p*nrm (marginal hn) f*nrm (marginal hn) g := by
  have h := new_signed hn hp h3 f g hf hg
  have old := old_centered hn he hp h3 w four f g hf hg
  dsimp only at h ⊢
  have v := mul_nonneg (mul_nonneg (show 0≤rp p from inv_nonneg.mpr (Real.sqrt_nonneg _))
    (show 0≤nrm (marginal hn) f from Real.sqrt_nonneg _)) (show 0≤nrm (marginal hn) g from Real.sqrt_nonneg _)
  cases skew <;> norm_num [price] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [(abs_le.mp h.1).1,(abs_le.mp h.1).2,(abs_le.mp h.2).1,(abs_le.mp h.2).2,
      (abs_le.mp old).1,(abs_le.mp old).2,v]

end Sarkozy.RecordInduction.UpperRepair.LineConstant
