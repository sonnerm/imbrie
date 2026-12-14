import imbrie.QUZkOp
import imbrie.QPD7Loc
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QUP3Gauge
import imbrie.QXFinal3

/-! # QRD7Gen · D7: the plain `opIn` of the gauge induction from the zone bundle, and `SlicesOnGuard` from `RowIn`

Roadmap item D7. Log: `QR_D7_log.md`.

`QPD7.gaugeStmt_routeART_F3_opIn` asks (O) the PLAIN clause `QUSur.OpInLoc` of the local run at every point
of `Dr''` and clock before the row's, and (G) `SlicesOnGuard` at the tested births. Here:

* (O) from the zone bundle (`QUZi.opInLoc_zone_F3B`, `QUFinP.hSm_B`): at every birth whose box lies in `Q`
  (a TESTED birth) the guard clips into `KmB`, so the zone form IS the plain clause (`opInLoc_tested`).
  The births whose box leaves `Q` (collar and ring births: `restrict Q` keeps the records whose `S` MEETS `Q`)
  have guards outside `KmB`; there the zone form only gives support in `clip S ∪ (KmB)ᶜ`
  (`QUZi.opIn_zone_out`, sharp). The plain clause at these births is the named Prop **`CollarOpIn`**.
* (G) from `QUZi.rowIn_F3B_wit` and `QUZx.hctx_of_rowIn` (`hctxF3`), no hypothesis.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRD7

open MBL ImbrieModel PX PX.RS I1OpStep I1OpRun I1WRun QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUO2aRun QUP3 QXFinal3

/-- **The residual of the operator clause: collar and ring births.** At every point `y` of `Dr''`, clock
`t` before the row's and birth `τ` of the clock whose box leaves `Q` (not tested), every bare or positive atom
assigned to `τ` after the pass of the local run at `y` acts inside the clip of `τ`'s guard. The zone clause
(`QUZi.opInLoc_zone_F3B`) gives only support in `clip S ∪ (KmB)ᶜ` there. -/
def CollarOpIn (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e,
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op

/-- **`QUSur.OpInLoc` at `F3` on `Dr''`** from the zone bundle (`gdB`, `c_p = 833`, `r0 = 0`) and `CollarOpIn`. -/
theorem opInLoc_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hcol : CollarOpIn P q par' γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty) (h0 : jOf (F3 P q).par e ≠ 0)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (F3 P q) par' γ L e n r) {t : ℕ} (ht : t < jOf (F3 P q).par e) :
    QUSur.OpInLoc (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro τ i _ _ j hj
    exact j.elim0
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  have hJ : jOf (F3 P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3 P q hγ) hW
  have hz := (QUZi.opInLoc_zone_F3B P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy.1 (k := t) (by omega)).2
  intro τ i hi hnt
  by_cases hb : (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e
  · refine hz τ ?_ i hi
    have := QUFinP.hSm_B P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j (ofBox e y) t
      (I1VCompose.tS τ) hb
    rw [hJ] at *
    exact this
  · exact hcol L e n r hr h0 y hy t ht τ i hb hi hnt

/-! ## (G): `SlicesOnGuard` at the tested births, from `RowIn` -/

/-- A witnessed row has positive volume (a principal exists, so a record exists, so `L ≠ 0`). -/
theorem pos_of_base {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hr : (rowBase'' F par' γ L e n r).Nonempty) : 0 < L := by
  obtain ⟨ω, hu, H, μ, hA, hμ, hBt, j, hj, hk, hm, i, hsel, -⟩ := hr
  rcases Nat.eq_zero_or_pos L with rfl | h
  · exact ((QULcL0.ord_empty_L0 _).false i).elim
  · exact h

/-- `RowIn` for fewer clocks. -/
theorem rowIn_mono {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} {K Km Kg A : ℕ → Finset (Fin L)}
    {Dk Dq R : ℕ → ℕ} {N N' : ℕ} (h : QUZx.RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N)
    (hN : N' ≤ N) : QUZx.RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N' where
  fam := h.fam
  hN := hN.trans h.hN
  kmg := h.kmg
  kg1 := h.kg1
  kgm := h.kgm
  agree := fun k hk => h.agree k (lt_of_lt_of_le hk hN)
  reach := fun k hk => h.reach k (lt_of_lt_of_le hk hN)
  diam := fun k hk => h.diam k (lt_of_lt_of_le hk hN)
  recD := fun k hk => h.recD k (lt_of_lt_of_le hk hN)

/-- **Dan's `hctx` (`SlicesOnGuard` at every tested birth of every point of `Dr''`) at `F3`, no hypothesis**
besides `γ` in range: `QUZx.hctx_of_rowIn` with `QUZi.rowIn_F3B_wit` (`c_p = 833`, `r0 = 0`) and
`QUFinP.hSm_B`. -/
theorem hctx_F3 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ} (hγ : (F3 P q).InRange γ) :
    ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ x ∈ Dr'' (F3 P q) par' γ L e n r, ∀ b ∈ QUO2a.Ix (F3 P q) (QUO2b.routeART (F3 P q) par' γ) L e r,
        QUO2b.SlicesOnGuard (F3 P q) par' γ L e r.1 b.1 b.2 x :=
  QUZx.hctx_of_rowIn (QXFinal.legal_X P.densityBound hγ) (I1HistAdm.ofReg_mono _)
    (fun L e _ _ k => QUFinP.KmB P q 833 0 L e (jOf (F3 P q).par e) k)
    fun L e n r hr h0 => by
      have hL0 : 0 < L := pos_of_base hr
      obtain ⟨ω, hu, H, μ, hA, hμ, hBt, j, hj, hk, hm, -⟩ := hr
      have hW : RowWit (F3 P q) par' γ L e r.1 ω H μ j := ⟨hu, hA, hμ, hBt, hj, hk, hm⟩
      have hJ : jOf (F3 P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3 P q hγ) hW
      have hin := QUZi.rowIn_F3B_wit P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num) (by norm_num)
      have hin' := rowIn_mono hin (N' := jOf (F3 P q).par e) (by omega)
      rw [hJ] at hin' ⊢
      exact ⟨hL0, QUFinP.hSm_B P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j (QPLR.wL e ω),
        ω, H, μ, j, _, _, _, _, _, _, hW, hin'⟩

/-- A tested birth of a clock before the row's is an index of the route's birth set. -/
theorem mem_Ix_of_tst (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'')
    {b : Bix} (hb : QUO2a.Tst F γ L e r.1 b) :
    b ∈ QUO2a.Ix F (QUO2b.routeART F par' γ) L e r :=
  Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨b.1, Finset.mem_range.2 hb.2.1,
    Finset.mem_image.2 ⟨b.2, List.mem_toFinset.2 hb.1, rfl⟩⟩, hb⟩

/-! ## The gauge statement at `F3` -/

/-- **P3b (`QUO2a.GaugeStmt`) at route B with the run's tables (`QUO2b.routeART`) at `F3 P q`**, `γ` in range,
any number of new tables per clock, from the single named residual `CollarOpIn` (the plain `opIn` at the births
whose box leaves `Q`). (T), (UA), (FL), (G) and `opIn` at every tested birth are proved. -/
theorem gaugeStmt_routeART_F3 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hcol : CollarOpIn P q par' γ) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeART (F3 P q) par' γ) := by
  have hop : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
      jOf (F3 P q).par e ≠ 0 → ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e,
        QUSur.OpInLoc (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t := by
    intro L e n r hr h0 y hy t ht
    exact opInLoc_F3 P q hγ hcol hr h0 hy ht
  have hG : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
      jOf (F3 P q).par e ≠ 0 → ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ j < jOf (F3 P q).par e,
        ∀ τ : TIx L (bsj r j), QUO2a.Tst (F3 P q) γ L e r.1 (j, (bsj r j).get τ.1) →
          QUO2b.SlicesOnGuard (F3 P q) par' γ L e r.1 j ((bsj r j).get τ.1) y := by
    intro L e n r hr h0 y hy j hj τ hT
    exact hctx_F3 P q par' hγ L e n r hr h0 y hy (j, (bsj r j).get τ.1)
      (mem_Ix_of_tst _ par' γ L e r hT)
  exact QPD7.gaugeStmt_routeART_F3_opIn P q par' hγ hop hG

/-- **`GaugeGR` at `rowI` for route `routeART`** at `F3 P q`, on every point set and pair set inside the row's
domain, from `CollarOpIn`. -/
theorem gaugeGR_routeART_F3 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hcol : CollarOpIn P q par' γ)
    (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty)
    (h0 : jOf (F3 P q).par e ≠ 0) {D : Set (coords e → ℝ)} {Pr : (coords e → ℝ) → (coords e → ℝ) → Prop}
    (hDd : D ⊆ (QPFRow.rowI (F3 P q) par' γ L e n r).dom)
    (hPd : ∀ x y, Pr x y → x ∈ (QPFRow.rowI (F3 P q) par' γ L e n r).dom ∧
      y ∈ (QPFRow.rowI (F3 P q) par' γ L e n r).dom) :
    QPFRowRad.GaugeGR (QPFRow.routeI (F3 P q) par' γ (QUO2b.routeART (F3 P q) par' γ) L e n r) D Pr :=
  QPFRowRad.gaugeGR_of_G hDd hPd
    ((QPFRow.gaugeStmt_iff _).1 (gaugeStmt_routeART_F3 P q par' hγ hcol) L e n r hr h0)

end QRD7

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QRD7
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.RS I1OpStep I1OpRun I1WRun QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3

def CollarOpIng (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty → jOf (F3g Crec P q).par e ≠ 0 →
    ∀ y ∈ Dr'' (F3g Crec P q) par' γ L e n r, ∀ t < jOf (F3g Crec P q).par e,
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t).st.atom i).op

end QRD7
namespace QRD7
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.RS I1WRun QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3

theorem opInLoc_F3g (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hcol : (CollarOpIng Crec) P q par' γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty) (h0 : jOf (F3g Crec P q).par e ≠ 0)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (F3g Crec P q) par' γ L e n r) {t : ℕ} (ht : t < jOf (F3g Crec P q).par e) :
    QUSur.OpInLoc (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro τ i _ _ j hj
    exact j.elim0
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3g P q hγ) hW
  have hz := (QUZi.opInLoc_zone_F3Bg P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy.1 (k := t) (by omega)).2
  intro τ i hi hnt
  by_cases hb : (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e
  · refine hz τ ?_ i hi
    have := QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j (ofBox e y) t
      (I1VCompose.tS τ) hb
    rw [hJ] at *
    exact this
  · exact hcol L e n r hr h0 y hy t ht τ i hb hi hnt

theorem hctx_F3g (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) :
    ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty → jOf (F3g Crec P q).par e ≠ 0 →
      ∀ x ∈ Dr'' (F3g Crec P q) par' γ L e n r, ∀ b ∈ QUO2a.Ix (F3g Crec P q) (QUO2b.routeART (F3g Crec P q) par' γ) L e r,
        QUO2b.SlicesOnGuard (F3g Crec P q) par' γ L e r.1 b.1 b.2 x :=
  QUZx.hctx_of_rowIn (QXFinal.legal_X P.densityBound hγ) (I1HistAdm.ofReg_mono _)
    (fun L e _ _ k => (QUFinP.KmBg Crec) P q 833 0 L e (jOf (F3g Crec P q).par e) k)
    fun L e n r hr h0 => by
      have hL0 : 0 < L := pos_of_base hr
      obtain ⟨ω, hu, H, μ, hA, hμ, hBt, j, hj, hk, hm, -⟩ := hr
      have hW : RowWit (F3g Crec P q) par' γ L e r.1 ω H μ j := ⟨hu, hA, hμ, hBt, hj, hk, hm⟩
      have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3g P q hγ) hW
      have hin := QUZi.rowIn_F3B_witg P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num) (by norm_num)
      have hin' := rowIn_mono hin (N' := jOf (F3g Crec P q).par e) (by omega)
      rw [hJ] at hin' ⊢
      exact ⟨hL0, QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j (QPLR.wL e ω),
        ω, H, μ, j, _, _, _, _, _, _, hW, hin'⟩

end QRD7
