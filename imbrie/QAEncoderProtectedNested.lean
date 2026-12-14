import imbrie.QASelectedBox

/-! # Every earlier birth meeting a tested guard is also tested -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "H₀" => QPRLT1.decH (Prod.fst (Prod.fst r))
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "B₀" => I1WRun.boxS (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) 0 L (k+1) (I1VCompose.tS τ)

variable {s : ℕ} {ν : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) s)}

omit [QRPC.Adm Crec] in
theorem pad_growth (h : s < k) :
    QPGeoFz.padK F₀ γ s + 216 * QPConstEx.aT (s+1) ≤ QPGeoFz.padK F₀ γ k := by
  have h0 : (F₀).bp.k0 ≤ s+1 := Nat.succ_pos s
  have hp := QCZone.padK_succ (F₀).bp ((F₀).P γ) h0
  change QPGeoFz.padK F₀ γ (s+1) =
    QPGeoFz.padK F₀ γ s + (12355 * QPConstEx.aT (s+1+1) + 3 * QPConstEx.aT (s+1)) at hp
  have hh : QPGeoFz.padK F₀ γ (s+1) ≤ QPGeoFz.padK F₀ γ k :=
    QCZone.padK_mono (F₀).bp ((F₀).P γ) (h0.trans (s+1).le_succ) (Nat.succ_le_succ h)
  have hA : QPConstEx.aT (s+1) < QPConstEx.aT (s+1+1) := QPConstEx.aT_strictMono (s+1).lt_succ_self
  omega

omit [QRPC.Adm Crec] in
theorem nested_boxes {Q : PP.Iv} (hr : Register H₀ Q) (hs : s < k)
    (hm : (clip L (I1VCompose.tS ν) ∩ clip L (I1VCompose.tS τ)).Nonempty) :
    (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (s+1) (I1VCompose.tS ν)).sites ⊆ (B₀).sites := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨h1,h2⟩ := mem_clip.mp (Finset.mem_inter.mp hz).1
  obtain ⟨h3,h4⟩ := mem_clip.mp (Finset.mem_inter.mp hz).2
  have hL := z.isLt
  have hw := guard_width hr ν
  rw [QPPiv9b.len_eq] at hw
  have hp := pad_growth (Crec := Crec) (P := P) (γ := γ) hs
  change (PX.RP.boxOf 0 L (I1VCompose.tS ν) (QPGeoFz.padK F₀ γ s)).sites ⊆
    (PX.RP.boxOf 0 L (I1VCompose.tS τ) (QPGeoFz.padK F₀ γ k)).sites
  exact QFRlBox.boxOf_sites_sub (by omega) (by omega) (by omega) (by omega) (by omega)

omit [QRPC.Adm Crec] in
theorem nested_test {Q : PP.Iv} (hr : Register H₀ Q) (hs : s < k)
    (ht : QUO2a.Tst F₀ γ L e r.1 (k,(I1OpRun.birthsAt H₀ k).get τ.1))
    (hm : (clip L (I1VCompose.tS ν) ∩ clip L (I1VCompose.tS τ)).Nonempty) :
    QUO2a.Tst F₀ γ L e r.1 (s,(I1OpRun.birthsAt H₀ s).get ν.1) :=
  ⟨List.get_mem _ _, hs.trans ht.2.1, (nested_boxes (Crec := Crec) (P := P)
    (γ := γ) hr hs hm).trans ht.2.2⟩


end QAProtected
