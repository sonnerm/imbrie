import imbrie.QAEncoderDirectDomain
import imbrie.QAGaugeDomain
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef

/-! # Type II domain with local isolation at every retained row -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT2Cat QAAligned
namespace QAGauge.BoxSafe

def dom (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    Set (crd (QuC e) → ℝ) :=
  Box.dom T F γ L e c ∩ {x | ∀ r ∈ c.rows, guarded (QPFRow.rowII T F γ L e c r) e x}

def sem (T : T2Par) (F : RuleFam) (γ : ℝ) : QPGhE.ClsSem :=
  { QPGhE.semG T F γ with dom := dom T F γ }

def Plain (T : T2Par) (F : RuleFam) (γ : ℝ) (G : QPBXTCCertP.DRGeoP)
    (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ Pl : QPBXTCCert.Plan T F γ L e n c C dstar, QPBXTCCertP.AdmP G Pl →
    ∀ v o, QPBXTCCertP.OwnAt G Pl v o →
    let ρ := QPFRow.rowII T F γ L e c (c.rows.get v)
    let b := Pl.d.pivot (Pl.d.group v)
    let lead := QPBXTCCertP.OwnW.lead (QRM11.prov T F γ) L e c (c.rows.get v) o
    ∀ x y, QPFRowRad.JointP (dom T F γ L e c) b x y →
      |(QPFRow.val ρ y - lead y) - (QPFRow.val ρ x - lead x)| ≤
        QPDRA2.rho (QPDR.piv b) (fun k => QPGeoFz.betaFz C dstar (Pl.kind v k)) x y

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

def Actual (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : PX.ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      let e := QPT2Cover.key F γ ω L j i
      ∀ c, QPRLT2.LocData F γ L ω j e c → ∀ r : KRow, r.t ≤ j →
        guarded (QPFRow.rowII T F γ L e c r) e (QPT2Moment.sample (crd (QuC e)) ω)

theorem cover {X : QPT2Code.ActualBX F γ} (hg : Actual T F γ) (hR : QPRLT2.RowsOK X)
    (h : QPGhE.CoverOblS (QPGhE.semG T F γ) X) : QPGhE.CoverOblS (sem T F γ) X := by
  intro L ω j i t hf p hp
  obtain ⟨hd, hr⟩ := Box.cover h L ω j i t hf p hp
  exact ⟨⟨hd,fun r hm => hg L ω j i t hf _ (QPRLT2.locData_of_rec X hp) r
      (hR L ω j i t hf p hp r hm).1⟩,hr⟩


theorem dom_perm (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (c c' : T2Class) (hm : c.mask = c'.mask)
    (hh : c.hist = c'.hist) (hp : c.piv = c'.piv) (σ : Fin c'.rows.length ≃ Fin c.rows.length)
    (hσ : ∀ i, c'.rows.get i = c.rows.get (σ i)) :
    dom T F γ L e c' = dom T F γ L e c := by
  obtain ⟨m,h,r,p⟩ := c
  obtain ⟨m',h',r',p'⟩ := c'
  simp only at hm hh hp
  subst hm hh hp
  simp only at hσ
  ext x
  change (_ ∧ ∀ b ∈ r', guarded _ _ _) ↔ (_ ∧ ∀ b ∈ r, guarded _ _ _)
  refine and_congr_right fun _ => ⟨fun h b hb => ?_,fun h b hb => ?_⟩
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.1 hb
    exact h _ (by rw [← σ.apply_symm_apply i,← hσ]; exact List.get_mem _ _)
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.1 hb
    exact h _ (by rw [hσ]; exact List.get_mem _ _)

end QAGauge.BoxSafe
