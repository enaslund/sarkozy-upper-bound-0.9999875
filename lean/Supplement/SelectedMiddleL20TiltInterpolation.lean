module

public import Supplement.SelectedMiddleL20TiltPrices
public import Supplement.SelectedMiddleUniformChamberVerified

/-! Interpolation after normalization. The old unweighted operator is reused
at mass one. Only the remaining weighted rectangle passes through compression
and removal of cross-half coincidences. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted

open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering Sarkozy.PartV
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime]

noncomputable def residualWeight (τ t : ℝ) (x y : Full p) :=
  τ+2*t*etaBar score x y+t^2*sqMean score x y

noncomputable def ordinary (p : ℕ) (τ t : ℝ) :=
  τ + 2*t*(2+1/Real.sqrt p)+t^2*(2+1/Real.sqrt p)^2

noncomputable def excess (p : ℕ) (t : ℝ) := 2*t*Real.sqrt p+t^2*p

theorem quadratic {τ t h m : ℝ} (hτ : 0≤τ) (ht : 0≤t) (hb : |h| ≤ m) :
    |τ+2*t*h+t^2*h^2|≤τ+2*t*m+t^2*m^2 := by
  have A := abs_add_le τ (2*t*h)
  rw [abs_of_nonneg hτ,abs_mul,abs_of_nonneg (by positivity : 0≤2*t)] at A
  have B := abs_add_le (τ+2*t*h) (t^2*h^2)
  rw [abs_of_nonneg (by positivity : 0≤t^2*h^2)] at B
  exact B.trans (add_le_add (A.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))))
    (mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hb 2) (sq_nonneg t)))

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem residual_deletion (τ t : ℝ) (hτ : 0≤τ) (ht : 0≤t) (hp : 64≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6≤Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*residualWeight τ t x y) f g|≤
      deletionPrice p (ordinary p τ t) (excess p t)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let W (h : ℝ) := τ+2*t*h+t^2*h^2
  let K (j : Fin 3) (x y : Full p) := collK x y*W (score j x y)
  have E : (fun x y : Full p => collK x y*residualWeight τ t x y) = fun x y => (1/3:ℝ)*∑ j,K j x y := by
    funext x y; simp only [residualWeight,etaBar,sqMean,W,K,Fin.sum_univ_three]; ring
  rw [E]
  have H (j : Fin 3) := score_deletion_excess W (ordinary p τ t) (excess p t)
    (by unfold ordinary; positivity) (by unfold excess; positivity) h3 hp w h6
    (fun k x y h => quadratic hτ ht (abs_score_ordinary k x y h3 w h)) (fun k x y h => by
      have he := quadratic hτ ht (abs_score_spike k x y h)
      rw [Real.sq_sqrt (Nat.cast_nonneg p)] at he
      apply he.trans
      unfold excess ordinary
      have h1 : 0≤2*t*(2+1/Real.sqrt p) := by positivity
      have h2 : 0≤t^2*(2+1/Real.sqrt p)^2 := by positivity
      linarith only [h1,h2]) j f g
  exact average _ K _ f g H

theorem weighted_form (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6≤Fintype.card (ZMod p)) (w : (ZMod 6 × Fin 2→ZMod p)→ℝ) (f g : (Half→ZMod p)→ℝ) :
    kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (BlockInputs.wKer cut hn w) f g =
      kernelForm (halfLaw h6) (halfLaw h6) (fun x y => (K0 x y * w (cut.glue (physical x) (physical y))) /
        (Z0 h6*(graphLaw cut.G hn).expect w)) (f ∘ physical) (g ∘ physical) := by
  rw [kernelForm_apply,kernelForm_apply,expect hn h6]
  apply FiniteLaw.expect_congr; intro x
  dsimp only [Function.comp_apply]
  rw [expect hn h6]
  congr 1
  apply FiniteLaw.expect_congr; intro y
  simp only [Function.comp_apply,BlockInputs.wKer,←raw h3 x y,←normalizer h3 hn h6]
  congr 1
  change _/(cut.cutZ hn * _) = (2^16*cut.cutK (physical x) (physical y)*_)/(2^16*cut.cutZ hn*_)
  simp only [mul_inv_rev,div_eq_mul_inv]
  norm_num
  ring

/-- A full lower bound on the unconditioned, softened interpolating rectangle
suffices for the corresponding true chamber bound. Both old-root and
new-root masses in the returned coefficient are the actual normalizers. -/
theorem interpolated_lower_priced (u : ℚ) (τ c g0 D : ℝ) (ht1 : τ≤1)
    (h3 : p%4=3) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6≤Fintype.card (ZMod p))
    (deleted : ∀ v : Full p→ℝ, kernelForm (halfLaw h6) (halfLaw h6)
      (fun x y => collK x y*residualWeight τ (u:ℝ) x y) v v ≤ D*nrm (halfLaw h6) v*nrm (halfLaw h6) v)
    (old : ∀ f : (Half→ZMod p)→ℝ, -g0*nrm (cut.halfLaw hn) f^2 ≤
      kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (BlockInputs.wKer cut hn (weight p .uniform)) f f)
    (soft : ∀ f : Full p→ℝ, -c*nrm (fullLaw p) f^2 ≤ kernelForm (fullLaw p) (fullLaw p)
      (fun x y => Ksoft x y*residualWeight τ (u:ℝ) x y) f f) (f : (Half→ZMod p)→ℝ) :
    -(((1-τ)*g0 + ((c/prob (fullLaw p) Avoid + D)/Z0 h6)) /
      (graphLaw cut.G hn).expect (individualWeight p u))*nrm (cut.halfLaw hn) f^2 ≤
      kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (BlockInputs.wKer cut hn (individualWeight p u)) f f := by
  let ν := halfLaw h6
  let v := f ∘ physical
  let oldK := cutT (F:=ZMod p) h6
  let S (x y : Full p) := Ksoft x y*residualWeight τ (u:ℝ) x y
  let C (x y : Full p) := collK x y*residualWeight τ (u:ℝ) x y
  let P := prob (fullLaw p) Avoid
  let m := (graphLaw cut.G hn).expect (individualWeight p u)
  let Z := Z0 (F:=ZMod p) h6
  have hZ : 0<Z := by dsimp only [Z]; rw [←normalizer h3 hn h6]; positivity [cut.cutZ_pos hn]
  have hm : 0 < m := expect_pos_of_pos _ (individualWeight_pos p u)
  have H := old f
  rw [uniform_form h3 hn h6,norm hn h6] at H
  change -g0*nrm ν v^2≤kernelForm ν ν oldK v v at H
  have H' := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr ht1)
  have L := condLaw_lower (fullLaw p) Avoid (hP_pos h6) S soft v
  change -(c/P)*nrm ν v^2 ≤ kernelForm ν ν S v v at L
  have B' := deleted v
  change kernelForm ν ν C v v ≤ D*nrm ν v*nrm ν v at B'
  have kernel : (fun x y : Full p => K0 x y*individualWeight p u (cut.glue (physical x) (physical y))/(Z*m)) =
      fun x y => ((1-τ)*oldK x y+Z⁻¹*S x y+(-Z⁻¹)*C x y)/m := by
    funext x y
    dsimp only [oldK,cutT,S,C,residualWeight]
    rw [individual_weight,K0_eq]
    change _/(Z*m)=((1-τ)*((Ksoft x y-collK x y)/Z)+_+_)/m
    ring
  rw [weighted_form h3 hn h6,norm hn h6,kernel,Layer.kernelForm_div_const,kernelForm_lin3]
  change -(((1-τ)*g0+(c/P+D)/Z)/m)*nrm ν v^2≤((1-τ)*kernelForm ν ν oldK v v+
    Z⁻¹*kernelForm ν ν S v v+ -Z⁻¹*kernelForm ν ν C v v)/m
  rw [le_div_iff₀ hm]
  have J : -(c/P+D)*nrm ν v^2 ≤ kernelForm ν ν S v v-kernelForm ν ν C v v := by linarith only [L,B']
  have J' := mul_le_mul_of_nonneg_left J (inv_nonneg.mpr hZ.le)
  have e : -(((1-τ)*g0+(c/P+D)/Z)/m)*nrm ν v^2*m =
      -((1-τ)*g0+(c/P+D)*Z⁻¹)*nrm ν v^2 := by field_simp
  rw [e]
  linarith only [H',J']

theorem interpolated_lower (u : ℚ) (τ c g0 : ℝ) (hu : 0≤(u:ℝ)) (ht : 0≤τ) (ht1 : τ≤1)
    (hp : 2^24≤p) (h3 : p%4=3) (w : Target.Weil) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6≤Fintype.card (ZMod p))
    (old : ∀ f : (Half→ZMod p)→ℝ, -g0*nrm (cut.halfLaw hn) f^2 ≤
      kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (BlockInputs.wKer cut hn (weight p .uniform)) f f)
    (soft : ∀ f : Full p→ℝ, -c*nrm (fullLaw p) f^2 ≤ kernelForm (fullLaw p) (fullLaw p)
      (fun x y => Ksoft x y*residualWeight τ (u:ℝ) x y) f f) (f : (Half→ZMod p)→ℝ) :
    -(((1-τ)*g0 + ((c/prob (fullLaw p) Avoid + deletionPrice p (ordinary p τ u) (excess p u))/Z0 h6)) /
      (graphLaw cut.G hn).expect (individualWeight p u))*nrm (cut.halfLaw hn) f^2 ≤
      kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (BlockInputs.wKer cut hn (individualWeight p u)) f f :=
  interpolated_lower_priced u τ c g0 _ ht1 h3 hn h6
    (fun v => (le_abs_self _).trans (residual_deletion τ (u:ℝ) ht hu (by omega) h3
      (weilBound_of_target w p (by omega)) h6 v v)) old soft f

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
