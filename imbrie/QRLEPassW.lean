import imbrie.QUZcVal
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1RPShell
import imbrie.QLShell

/-! # QRLEPassW · shells, `Aĝ`, residual for ARBITRARY primitives agreeing in the sense of `PrimAgree`
(`QUZ.C.Ahat_shellEZ`, `Aghat_eqZ`, `R_eqZ` with the rule's primitives replaced by `π`, `π'`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRLE.PassW

open ImbrieModel PX PX.PW I1RLDefs I1QNat I1RPShell QLShell

variable {L : ℕ} {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}

/-- The shells agree as capped operators. -/
theorem ahat_shell (e : LocIso K' Y Y') (hm : SameMeta P P') (hs : SameVal P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (g : OSub K' Y)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K)
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
    (hA : ∀ u : ShellIx (ASub K' Y), AdmQ Y.st g.1 (smap Subtype.val u) →
      π'.A (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u)) = π.A g.1 (smap Subtype.val u))
    (t : {t // t ∈ Weak.shells Y.st g.1}) :
    I1WPass.Ahat P' Y'.st π' (e.eo g).1 (shellE e hb hb' hcl hcl' g hg t).1 =
      I1WPass.Ahat P Y.st π g.1 t.1 := by
  obtain ⟨u, h1, h2⟩ := shellE_val e hb hb' hcl hcl' g hg t
  have hadm : AdmQ Y.st g.1 (smap Subtype.val u) := by
    rw [← h1]; exact (mem_shells_iff _ _ _).1 t.2
  have hA' := hA u hadm
  have hcr := crowded_iff e hm g
  rw [h1, h2]
  unfold I1WPass.Ahat I1WPass.cap Weak.tM
  rw [hA', tGrade_eq e hm g u, tWeight_eq e hm g u, hs.M]
  by_cases hc : Weak.Crowded P Y.st g.1
  · simp only [hc, hcr.2 hc, ↓reduceIte]
  · simp only [hc, mt hcr.1 hc, ↓reduceIte]


/-- `Aĝ` agrees. -/
theorem aghat_eq (e : LocIso K' Y Y') (hm : SameMeta P P') (hs : SameVal P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (g : OSub K' Y)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K)
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
    (hA : ∀ u : ShellIx (ASub K' Y), AdmQ Y.st g.1 (smap Subtype.val u) →
      π'.A (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u)) = π.A g.1 (smap Subtype.val u)) :
    I1WPass.Aghat P' Y'.st π' (e.eo g).1 = I1WPass.Aghat P Y.st π g.1 := by
  unfold I1WPass.Aghat Weak.acc
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort (Weak.shells Y.st g.1),
    ← Finset.sum_coe_sort (Weak.shells Y'.st (e.eo g).1)]
  symm
  apply Fintype.sum_equiv (shellE e hb hb' hcl hcl' g hg)
  intro t
  obtain ⟨-, -, -, h4⟩ := shellE_data (P := P) (P' := P') e hm hb hb' hcl hcl' g hg t
  rw [ahat_shell e hm hs hb hb' hcl hcl' g hg π π' hA t]
  by_cases ha : Weak.Accepted P Y.st g.1 t.1
  · simp only [ha, h4.2 ha, ↓reduceIte]
  · simp only [ha, mt h4.1 ha, ↓reduceIte]

/-- Support of `Aĝ` from the support of the shells. -/
theorem aghat_supp (P : Params) (X : State L) (g : X.ord.idx) (π : I1WPass.Prim X)
    (h : ∀ t ∈ Weak.shells X g, MFI.SupportedOn (X.part.phys (Weak.layer X (X.ord.entry g).book)) (π.A g t)) :
    MFI.SupportedOn (X.part.phys (Weak.layer X (X.ord.entry g).book)) (I1WPass.Aghat P X π g) := by
  unfold I1WPass.Aghat
  apply IntervalAverage.SupportedOn.sum'
  intro t ht
  have hts : t ∈ Weak.shells X g := (Finset.mem_filter.1 ht).1
  have hA := h t hts
  unfold I1WPass.Ahat
  exact fun j hj Q => (hA j hj Q).smul_right _

/-- **The residual `R_g`** agrees. -/
theorem r_eq (e : LocIso K' Y Y') (hm : SameMeta P P') (hs : SameVal P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (h : QUZ.C.ValInZ P P' K e Zn Zn') (g : OSub K' Y)
    (hbase : Y.st.part.phys (Weak.base Y.st g.1) ⊆ K)
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) (lng : Y.st.ord.idx → Prop) (lng' : Y'.st.ord.idx → Prop)
    (hl : lng' (e.eo g).1 ↔ lng g.1)
    (hgd : π'.gd (e.eo g).1 = π.gd g.1)
    (hA : ∀ u : ShellIx (ASub K' Y), AdmQ Y.st g.1 (smap Subtype.val u) →
      π'.A (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u)) = π.A g.1 (smap Subtype.val u))
    (hsup : ∀ t ∈ Weak.shells Y.st g.1,
      MFI.SupportedOn (Y.st.part.phys (Weak.layer Y.st (Y.st.ord.entry g.1).book)) (π.A g.1 t)) :
    PX.FC.R P' Y'.st π' lng' (e.eo g).1 = PX.FC.R P Y.st π lng g.1 := by
  unfold PX.FC.R
  by_cases hlg : lng g.1
  · simp only [hlg, hl.2 hlg, ↓reduceIte]
    exact h.val.ord g
  · simp only [hlg, mt hl.1 hlg, ↓reduceIte]
    have hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K := (I1RPAcc.book_sub_base Y g.1).trans hbase
    have hlay : Y.st.part.phys (Weak.layer Y.st (Y.st.ord.entry g.1).book) ⊆ K :=
      (Y.st.part.phys_mono (I1MSupp.layer_sub_base Y.st g.1)).trans hbase
    have hgoff : I1WPass.goff Y'.st π' (e.eo g).1 = I1WPass.goff Y.st π g.1 := by
      unfold I1WPass.goff
      rw [hgd, h.val.ord g]
    rw [hgoff, aghat_eq e hm hs hb hb' hcl hcl' g hg π π' hA,
      QUZ.C.comm_D_eqZ e h.val h.z h.z' (hlay.trans h.hK) (hlay.trans h.hK')
        (QLPass.allClos_mono h.clos hlay) (QLPass.allClos_mono h.clos' hlay)
        (aghat_supp P Y.st g.1 π hsup)]

end QRLE.PassW
