import imbrie.QCRem
import imbrie.QCPair
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPDRSplit
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QCRad · the frozen-frame argument in two-point RADIAL form on an ARBITRARY domain (task T2b)

`QUO2a` / `QCRem` state P3b (gauge), P4 (frozen), P5 (sensitivity), P6 (endpoint), P7 (product, closure) for
all line-connected pairs of `Dr''` and conclude `PairLip` on `Dr''`. The certificate route (`QCPair`, `QCCert`)
needs only: for two points `x`, `y = dil S u x` of a domain `D` on one radial ray, the bound of the remainder.
Here the same argument is run for such pairs only, on any `D`.

* **`rad_of_productFrames`** (generic; the radial form of `QUGCaRoot.pairLip_of_productFrames`): for a function
  `g`, a frame-dependent `Ψ`, comparison frames `π x y`, weights `J`, endpoint moduli `Me`, products `N`,
  frozen rates `βF` and total rates `β`:
  - `hgx`, `hgy`: `g x = Ψ x (π x x)` and `g y = Ψ y (π x y)` at the two points (gauge);
  - `hfro`: `|Ψ y (π x x) − Ψ x (π x x)| ≤ (Σ_{c∈S} βF_c |x_c|) |u − 1|` (frozen);
  - `hsens`: `|Ψ y (π x y) − Ψ y (π x x)| ≤ Σ_b J_b(y) dist (π x y b) (π x x b)` (sensitivity);
  - `hend`: `dist (π x y b) (π x x b) ≤ (Σ_{c∈S} Me_b(y)_c |x_c|) |u − 1|` (endpoint);
  - `hprod`: `J_b(y) Me_b(y)_c ≤ N_b(c)`, `hclos`: `βF_c + Σ_b N_b(c) ≤ β_c`;
  then `|g y − g x| ≤ (Σ_{c∈S} β_c |x_c|) |u − 1|`. EVERY hypothesis is used only at the pair
  `(x, dil S u x)` of the conclusion: no third point of the domain, no segment.
* `based_phi`, `based_psi`: the two gauge clauses from the gauge statement on `D` (P3b restricted to `D`)
  and, for the remainder form, the gauge clause of `Λ` on `D`.
* **`coreRowRad_of_psi`**: a pure-core row of the certificate (`QCPair.CoreRowRad F γ e n D Fx`) from M4 data
  on `D` (`QUDRBirth.CoreM4 F γ e n D`, already generic in the domain), `Fx = Fe` on `D`, and the radial
  D-forms of P3b/P4/P5/P6/P7 for the remainder `Ψ = Φ − Λ` (`QCRem.Lam` at one core datum), with
  `Σ_{c∈S} β_c ≤ ε^{κ_B m}/5`.
* **`freeRowRad_of_phi`**: a free-label row (`QCPair.FreeRowRad e D Fx`) from the radial D-forms for
  `Φ − a x_{k₀}` with `βf + Σ_b N_b(k₀) ≤ 2/5`.
These two feed `QCCert.rowsLate_of_rad`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QCRad
open QPT1Price QPDR QPRLK ImbrieModel.SLPolar QUO2aRun QUO2a QCRem

/-! ## 1. The radial root lemma -/

section Root
variable {κ ι Fm : Type*} [Dist Fm] [DecidableEq κ]

/-- **The product-frames root lemma for one radial pair.** -/
theorem rad_of_productFrames (S : Finset κ) (D : Set (κ → ℝ)) (g : (κ → ℝ) → ℝ) (I : Finset ι)
    (Ψ : (κ → ℝ) → (ι → Fm) → ℝ) (π : (κ → ℝ) → (κ → ℝ) → ι → Fm) (J : ι → (κ → ℝ) → ℝ)
    (Me : ι → (κ → ℝ) → κ → ℝ) (N : ι → κ → ℝ) (βF β : κ → ℝ)
    (hJ0 : ∀ b ∈ I, ∀ y ∈ D, 0 ≤ J b y)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ S, J b y * Me b y c ≤ N b c)
    (hgy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      g (dil S u x) = Ψ (dil S u x) (π x (dil S u x)))
    (hgx : ∀ x ∈ D, g x = Ψ x (π x x))
    (hfro : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      |Ψ (dil S u x) (π x x) - Ψ x (π x x)| ≤ (∑ c ∈ S, βF c * |x c|) * |u - 1|)
    (hsens : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      |Ψ (dil S u x) (π x (dil S u x)) - Ψ (dil S u x) (π x x)| ≤
        ∑ b ∈ I, J b (dil S u x) * dist (π x (dil S u x) b) (π x x b))
    (hend : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ b ∈ I,
      dist (π x (dil S u x) b) (π x x b) ≤ (∑ c ∈ S, Me b (dil S u x) c * |x c|) * |u - 1|)
    (hclos : ∀ c ∈ S, βF c + ∑ b ∈ I, N b c ≤ β c) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      |g (dil S u x) - g x| ≤ (∑ c ∈ S, β c * |x c|) * |u - 1| := by
  intro x hx u hu hux
  have hterm : ∀ b ∈ I, J b (dil S u x) * dist (π x (dil S u x) b) (π x x b) ≤
      (∑ c ∈ S, N b c * |x c|) * |u - 1| := by
    intro b hb
    have h1 := hend x hx u hu hux b hb
    have h2 : J b (dil S u x) * ((∑ c ∈ S, Me b (dil S u x) c * |x c|) * |u - 1|) =
        (∑ c ∈ S, J b (dil S u x) * Me b (dil S u x) c * |x c|) * |u - 1| := by
      rw [← mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by ring
    calc J b (dil S u x) * dist (π x (dil S u x) b) (π x x b)
        ≤ J b (dil S u x) * ((∑ c ∈ S, Me b (dil S u x) c * |x c|) * |u - 1|) :=
          mul_le_mul_of_nonneg_left h1 (hJ0 b hb _ hux)
      _ = (∑ c ∈ S, J b (dil S u x) * Me b (dil S u x) c * |x c|) * |u - 1| := h2
      _ ≤ (∑ c ∈ S, N b c * |x c|) * |u - 1| :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun c hc =>
              mul_le_mul_of_nonneg_right (hprod b hb _ hux c hc) (abs_nonneg _)) (abs_nonneg _)
  have e1 : g (dil S u x) - g x =
      (Ψ (dil S u x) (π x (dil S u x)) - Ψ (dil S u x) (π x x)) +
        (Ψ (dil S u x) (π x x) - Ψ x (π x x)) := by
    rw [hgy x hx u hu hux, hgx x hx]
    ring
  have e2 : ∑ b ∈ I, (∑ c ∈ S, N b c * |x c|) * |u - 1| =
      (∑ c ∈ S, (∑ b ∈ I, N b c) * |x c|) * |u - 1| := by
    rw [← Finset.sum_mul, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
  calc |g (dil S u x) - g x|
      ≤ |Ψ (dil S u x) (π x (dil S u x)) - Ψ (dil S u x) (π x x)| +
          |Ψ (dil S u x) (π x x) - Ψ x (π x x)| := by
        rw [e1]
        exact abs_add_le _ _
    _ ≤ (∑ b ∈ I, (∑ c ∈ S, N b c * |x c|) * |u - 1|) +
          (∑ c ∈ S, βF c * |x c|) * |u - 1| :=
        add_le_add ((hsens x hx u hu hux).trans (Finset.sum_le_sum hterm)) (hfro x hx u hu hux)
    _ = (∑ c ∈ S, (βF c + ∑ b ∈ I, N b c) * |x c|) * |u - 1| := by
        rw [e2, ← add_mul, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun c _ => by ring
    _ ≤ (∑ c ∈ S, β c * |x c|) * |u - 1| :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum fun c hc =>
            mul_le_mul_of_nonneg_right (hclos c hc) (abs_nonneg _)) (abs_nonneg _)

end Root

/-! ## 2. Rows on an arbitrary domain -/

section Rows
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Rt : Route F) (L : ℕ) (e : CD.Key) (n : ℕ)
  (r : RowKey'')

/-- **`Ψ = Φ − Λ` of a row at one core datum.** -/
abbrev PsiD (cd : CoreDat L) (y : coords e → ℝ) (p : Bix → Frm L) : ℝ :=
  PhiRt F par' γ Rt L e r y p - Lam F par' γ L e r.1 cd (Rt.T L e r) (Rt.cn L e r) y p

variable {F par' γ Rt L e n r}

/-- **The based gauge on a domain**: from P3b at two points of `D`, `Fe y = Φ y (π x y)`. -/
theorem based_phi {D : Set (coords e → ℝ)}
    (hg : ∀ x ∈ D, ∀ y ∈ D, QUT1Ref.Fe F par' γ L e r.1 y =
      FeR F par' γ L e r.1 (gaugeProv F γ L e (Rt.T L e r) (Rt.pv L e n r) x y) (Rt.cn L e r) y)
    {x y : coords e → ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    QUT1Ref.Fe F par' γ L e r.1 y = PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x y) := by
  rw [hg x hx y hy]
  exact (phi_piF F par' γ L e r.1 _ _ _ x y).symm

/-- **The based gauge of the remainder on a domain**: with the gauge clause of `Λ` at the two points,
`Fe y − eigΛ K ia ib y = Ψ y (π x y)`. -/
theorem based_psi {D : Set (coords e → ℝ)} (cd : CoreDat L) {d : ℕ}
    (K : (coords e → ℝ) → Matrix (Fin d) (Fin d) ℂ) (ia ib : Fin d)
    (hg : ∀ x ∈ D, ∀ y ∈ D, QUT1Ref.Fe F par' γ L e r.1 y =
      FeR F par' γ L e r.1 (gaugeProv F γ L e (Rt.T L e r) (Rt.pv L e n r) x y) (Rt.cn L e r) y)
    (hlam : ∀ x ∈ D, ∀ y ∈ D,
      Lam F par' γ L e r.1 cd (Rt.T L e r) (Rt.cn L e r) y (piRt F par' γ Rt L e n r x y) =
        eigΛ K ia ib y)
    {x y : coords e → ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    QUT1Ref.Fe F par' γ L e r.1 y - eigΛ K ia ib y =
      PsiD F par' γ Rt L e r cd y (piRt F par' γ Rt L e n r x y) := by
  rw [based_phi hg hx hy, ← hlam x hx y hy]

/-- **A pure-core row of the certificate from the radial D-forms of the remainder statements.** -/
def coreRowRad_of_psi (cd : CoreDat L) {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 F γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (ext : ∀ x ∈ D, Fx x = QUT1Ref.Fe F par' γ L e r.1 x)
    (Jf : Bix → (coords e → ℝ) → ℝ) (Mf : Bix → (coords e → ℝ) → coords e → ℝ)
    (Nf : Bix → coords e → ℝ) (βF β : coords e → ℝ)
    (hJ0 : ∀ b ∈ Ix F Rt L e r, ∀ y ∈ D, 0 ≤ Jf b y)
    (hprod : ∀ b ∈ Ix F Rt L e r, ∀ y ∈ D, ∀ c ∈ M.S, Jf b y * Mf b y c ≤ Nf b c)
    (hgy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D →
      QUT1Ref.Fe F par' γ L e r.1 (dil M.S u x) - eigΛ M.K M.ia M.ib (dil M.S u x) =
        PsiD F par' γ Rt L e r cd (dil M.S u x) (piRt F par' γ Rt L e n r x (dil M.S u x)))
    (hgx : ∀ x ∈ D, QUT1Ref.Fe F par' γ L e r.1 x - eigΛ M.K M.ia M.ib x =
      PsiD F par' γ Rt L e r cd x (piRt F par' γ Rt L e n r x x))
    (hfro : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D →
      |PsiD F par' γ Rt L e r cd (dil M.S u x) (piRt F par' γ Rt L e n r x x) -
          PsiD F par' γ Rt L e r cd x (piRt F par' γ Rt L e n r x x)| ≤
        (∑ c ∈ M.S, βF c * |x c|) * |u - 1|)
    (hsens : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D →
      |PsiD F par' γ Rt L e r cd (dil M.S u x) (piRt F par' γ Rt L e n r x (dil M.S u x)) -
          PsiD F par' γ Rt L e r cd (dil M.S u x) (piRt F par' γ Rt L e n r x x)| ≤
        ∑ b ∈ Ix F Rt L e r, Jf b (dil M.S u x) *
          dist (piRt F par' γ Rt L e n r x (dil M.S u x) b) (piRt F par' γ Rt L e n r x x b))
    (hend : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D → ∀ b ∈ Ix F Rt L e r,
      dist (piRt F par' γ Rt L e n r x (dil M.S u x) b) (piRt F par' γ Rt L e n r x x b) ≤
        (∑ c ∈ M.S, Mf b (dil M.S u x) c * |x c|) * |u - 1|)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ Ix F Rt L e r, Nf b c ≤ β c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β c)
    (budget : ∑ c ∈ M.S, β c ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * M.m)) :
    QCPair.CoreRowRad F γ e n D Fx where
  S := M.S
  S_ne := M.S_ne
  m := M.m
  m_le := M.m_le
  d := M.d
  K := M.K
  K_herm := M.K_herm
  K_hom := M.K_hom
  ia := M.ia
  ib := M.ib
  N := M.N
  N_nonneg := M.N_nonneg
  norm := M.norm
  test := M.test
  β := β
  β_nonneg := β_nonneg
  budget := budget
  rad := by
    intro x hx u hu hux
    rw [ext x hx, ext _ hux]
    exact rad_of_productFrames M.S D
      (fun z => QUT1Ref.Fe F par' γ L e r.1 z - eigΛ M.K M.ia M.ib z) (Ix F Rt L e r)
      (PsiD F par' γ Rt L e r cd) (piRt F par' γ Rt L e n r) Jf Mf Nf βF β hJ0 hprod hgy hgx hfro
      hsens hend hclos x hx u hu hux

/-- **A free-label row of the certificate from the radial D-forms of the `Φ`-statements.** -/
def freeRowRad_of_phi (k₀ : coords e) (a : ℝ) (ha : |a| = 2) {D : Set (coords e → ℝ)}
    (Fx : (coords e → ℝ) → ℝ) (ext : ∀ x ∈ D, Fx x = QUT1Ref.Fe F par' γ L e r.1 x)
    (Jf : Bix → (coords e → ℝ) → ℝ) (Mf : Bix → (coords e → ℝ) → coords e → ℝ)
    (Nf : Bix → coords e → ℝ) (βf : ℝ)
    (hJ0 : ∀ b ∈ Ix F Rt L e r, ∀ y ∈ D, 0 ≤ Jf b y)
    (hprod : ∀ b ∈ Ix F Rt L e r, ∀ y ∈ D, ∀ c ∈ ({k₀} : Finset (coords e)),
      Jf b y * Mf b y c ≤ Nf b c)
    (hgy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil {k₀} u x ∈ D →
      QUT1Ref.Fe F par' γ L e r.1 (dil {k₀} u x) =
        PhiRt F par' γ Rt L e r (dil {k₀} u x) (piRt F par' γ Rt L e n r x (dil {k₀} u x)))
    (hgx : ∀ x ∈ D, QUT1Ref.Fe F par' γ L e r.1 x =
      PhiRt F par' γ Rt L e r x (piRt F par' γ Rt L e n r x x))
    (hfro : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil {k₀} u x ∈ D →
      |(PhiRt F par' γ Rt L e r (dil {k₀} u x) (piRt F par' γ Rt L e n r x x) -
            a * dil {k₀} u x k₀) -
          (PhiRt F par' γ Rt L e r x (piRt F par' γ Rt L e n r x x) - a * x k₀)| ≤
        (∑ c ∈ ({k₀} : Finset (coords e)), βf * |x c|) * |u - 1|)
    (hsens : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil {k₀} u x ∈ D →
      |PhiRt F par' γ Rt L e r (dil {k₀} u x) (piRt F par' γ Rt L e n r x (dil {k₀} u x)) -
          PhiRt F par' γ Rt L e r (dil {k₀} u x) (piRt F par' γ Rt L e n r x x)| ≤
        ∑ b ∈ Ix F Rt L e r, Jf b (dil {k₀} u x) *
          dist (piRt F par' γ Rt L e n r x (dil {k₀} u x) b) (piRt F par' γ Rt L e n r x x b))
    (hend : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil {k₀} u x ∈ D → ∀ b ∈ Ix F Rt L e r,
      dist (piRt F par' γ Rt L e n r x (dil {k₀} u x) b) (piRt F par' γ Rt L e n r x x b) ≤
        (∑ c ∈ ({k₀} : Finset (coords e)), Mf b (dil {k₀} u x) c * |x c|) * |u - 1|)
    (hclos : βf + ∑ b ∈ Ix F Rt L e r, Nf b k₀ ≤ 2 / 5) :
    QCPair.FreeRowRad e D Fx where
  k₀ := k₀
  a := a
  a_abs := ha
  rad := by
    intro x hx u hu hux
    rw [ext x hx, ext _ hux]
    have h := rad_of_productFrames {k₀} D
      (fun z => QUT1Ref.Fe F par' γ L e r.1 z - a * z k₀) (Ix F Rt L e r)
      (fun y p => PhiRt F par' γ Rt L e r y p - a * y k₀) (piRt F par' γ Rt L e n r) Jf Mf Nf
      (fun _ => βf) (fun _ => 2 / 5) hJ0 hprod
      (fun x hx u hu hux => by rw [hgy x hx u hu hux])
      (fun x hx => by rw [hgx x hx])
      hfro
      (fun x hx u hu hux => by
        have := hsens x hx u hu hux
        rwa [sub_sub_sub_cancel_right])
      hend
      (fun c hc => by rw [Finset.mem_singleton.1 hc]; exact hclos)
      x hx u hu hux
    rw [Finset.sum_singleton] at h
    exact h

end Rows

end QCRad
