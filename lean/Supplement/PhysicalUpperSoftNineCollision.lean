module

public import Supplement.PhysicalUpperSoftNineCollisionPrice
public import Sarkozy.SpectralD.CxBridge
public import Sarkozy.SpectralD.OverlapPair

/-! The two-sided soft cross-collision operator on the actual graph law.
Both one-sided natural counts have been priced at all primes in the band. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.PartV
open Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts Sarkozy.InfluenceGlue Sarkozy.UpperComparison
open scoped InnerProductSpace
variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

theorem collision_form (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (D : Coeff) {a : ℕ}
    (ha : a≤819) (geom : collGeometry k D a) (f g : (I → ZMod p) → ℝ) :
    |kernelForm (halfLaw hn) (halfLaw hn) (collisionPart D) f g| ≤ (((a:ℝ)+1)/p)*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let μ := halfLaw hn
  let σ := incidence D
  let K := skCollKerColl (F:=ZMod p) σ (fun e => (D e.1 e.2:ℝ))
  let b := ((a:ℝ)+1)/p
  obtain ⟨dd,sh⟩ := geom
  have h₀ := natural_price hp k σ ha (sh false).1 (sh false).2
  have h₁ := natural_price hp k (skT σ) ha (sh true).1 (sh true).2
  have nn : 0≤b := by dsimp [b]; positivity
  have hs (i j : I) : σ i j≠0 → (σ i j:ZMod p)≠0 := by
    dsimp [σ,incidence]
    split <;> simp
  have hν : quadraticChar (ZMod p) ((-1:ℤ):ZMod p)= -1 := by
    simp only [Int.cast_neg,Int.cast_one]
    have h := Overlap.chiRe_neg_one (by omega : p≠2) h3
    unfold chiRe at h
    exact_mod_cast h
  have hop := sk_soft_collision_two_sided w (halfGraph k) σ hs (chart_nonempty hn)
    (n:=9) (by simp [I]) (fun i => by rw [ZMod.card]; exact (half_error hp k i).trans_lt (by norm_num))
    (fun e => (D e.1 e.2:ℝ)) (fun e => by exact_mod_cast dd e.1 e.2) hν
  rw [ZMod.card] at hop
  have bound := (Real.sqrt_le_sqrt (mul_le_mul h₀.2 h₁.2 h₁.1 nn)).trans_eq (Real.sqrt_mul_self nn)
  have op := Cx.kernelOp_norm_le_of_opBound (halfGraph k) (chart_nonempty hn) K nn (hop.mono (Real.sqrt_nonneg _) bound) (l2Map μ g)
  have normEq (s : (I → ZMod p) → ℝ) : ‖l2Map μ s‖=nrm μ s := by
    rw [norm_l2Map]
    simp only [nrm,Recentering.ip,pow_two]
  rw [show collisionPart (p:=p) D=K from funext fun x => funext (physical_collision D x),
      ←Spectral.inner_l2Map_kernelOp]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left op (norm_nonneg _)).trans_eq
  rw [normEq,normEq]
  ring

theorem physical_collision_prices (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) (f g : (I → ZMod p) → ℝ) :
    |kernelForm (halfLaw hn) (halfLaw hn) (collisionPart (old k)) f g| ≤ (((oldCollCap k:ℝ)+1)/p)*nrm (halfLaw hn) f*nrm (halfLaw hn) g ∧
    |kernelForm (halfLaw hn) (halfLaw hn) (collisionPart (new φ)) f g| ≤ (((newCollCap k:ℝ)+1)/p)*nrm (halfLaw hn) f*nrm (halfLaw hn) g :=
  ⟨collision_form hp h3 w hn _ (by fin_cases k <;> decide +kernel) (old_collision_geometry k) f g,
   collision_form hp h3 w hn _ (by fin_cases k <;> decide +kernel) (new_collision_geometry k φ hc) f g⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
