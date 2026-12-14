import imbrie.QUNearStep
import imbrie.I1ZDefs
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1QWord
import imbrie.I1RPCell
import imbrie.I1RPAcc
import imbrie.I1RPPass
import imbrie.QULocNF

/-! # QUNvNF · the correspondence of one completed pass, on the normal form: the descent relation (B1)

Round of 2026-12-08 00:25, worker `QUNv` (`UP_BRIEF2.md`). Log: `QU_NV_log.md`.

`QUNear.passIsoU` carries the correspondence of names through the completed pass, but as a composite through a
rewriting, so that its action on a new item was not available. Here the correspondence of the pass is BUILT on
the normal form of `QULocNF` (the roster of `PX.FC.cpassC` that does not read the primitives, the `R`-words
and the (ZN) words together), so that its action on every item is explicit by construction.

Input (`PCtx`): two states with the same names in the whole volume (`e : LocIso univ Y Y'`), parameters with
the same roster numbers, the state invariants the pass reads (`NearOK`), nonempty origin intervals of the
pending records ((P2)). The refusal is (f3) (`I1JPass.IsLongF`) on both sides.

* total equivalences of the old items and their metadata: `eoU_grade` … `epU_base`;
  `sel_eoU`, `short_eoU`, `lng_eoU`; the accepted shells `eAccU` (upstream's `I1RPAcc.eAccK` at `K = univ`),
  `eAccU_fst` (the principal of the partner shell is the partner principal), `eAccU_data`;
* `wordCongr` (words over two partitions, total form of `I1RPWordT.locCongr`), `wordCongr_len`,
  `wordCongr_seed`, `wordCongr_shell` (all `rfl`: same length, partner seed, partner shells in order),
  `wordCongr_grade`, `wordCongr_weight`, `wordCongr_book`;
* **the congruence of the normal forms** `cA`, `cO`, `cP` (atoms; ordinary records; pending records),
  with `rfl`-lemmas for every kind of item (`cA_inl`, `cA_inr`, `cO_inl`, `cO_word`, `cP_old`, `cP_res`,
  `cP_qword`, `cP_pwd`): THE DESCENT RELATION of one pass: an old item goes to the partner of the old
  item; the promoted atom and the residual of a principal `g` to those of the partner principal; a word
  to the word of the same length over the partner seed and the partner shells;
* their metadata: `aKindN_cA`, `aBookN_cA`, `oGradeN_cO`, `oAnchorN_cO`, `oWeightN_cO`, `oBookN_cO`,
  `pGradeN_cP`, `pAnchorN_cP`, `pWeightN_cP`, `pBookN_cP`, `pBaseN_cP`, `gIN_pOrigN_cP`;
* **`passIsoN`**: the correspondence of the two outputs as a `LocIso univ`, for ANY primitives `π`, `π'`,
  with `eaN_spec`, `eoN_spec`, `epN_spec`: in normal form it IS `cA`, `cO`, `cP`. With
  `QULocNF.op_atomE`, `op_ordE`, `op_pendE` the operator of an output item and of its partner are
  `aOpN π n`, `aOpN π' (cA n)` etc.: explicit functions of the old items and of the primitives.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QUNv

open MBL ImbrieModel PX PX.PW I1ZDefs I1RLDefs I1QNat I1QWord I1RPCell I1RPAcc I1RPPass
  QULocNF QUNear

variable {L : ℕ}

/-- The (f3) refusal of a state. -/
abbrev lF (P : Params) (Y : GState L) : Y.st.ord.idx → Prop := I1JPass.IsLongF P Y.st

/-- **The data of the correspondence of one pass.** -/
structure PCtx (P P' : Params) (Y Y' : GState L) where
  hm : SameMeta P P'
  hY : NearOK P (UL L) (UL L) Y
  hY' : NearOK P' (UL L) (UL L) Y'
  e : LocIso (UL L) Y Y'
  hne : ∀ q, (Y.ori q).I.Nonempty
  hne' : ∀ q, (Y'.ori q).I.Nonempty

/-! ## 1. The old items -/

section Old
variable {Y Y' : GState L} (e : LocIso (UL L) Y Y')

theorem eoU_apply (i : Y.st.ord.idx) : eoU e i = (e.eo ⟨i, Finset.subset_univ _⟩).1 := rfl

theorem eoU_grade (i : Y.st.ord.idx) : (Y'.st.ord.entry (eoU e i)).grade = (Y.st.ord.entry i).grade :=
  e.eo_grade ⟨i, Finset.subset_univ _⟩

theorem eoU_anchor (i : Y.st.ord.idx) :
    (Y'.st.ord.entry (eoU e i)).anchor = (Y.st.ord.entry i).anchor :=
  e.eo_anchor ⟨i, Finset.subset_univ _⟩

theorem eoU_weight (i : Y.st.ord.idx) :
    (Y'.st.ord.entry (eoU e i)).weight = (Y.st.ord.entry i).weight :=
  e.eo_weight ⟨i, Finset.subset_univ _⟩

theorem eoU_book (i : Y.st.ord.idx) :
    Y'.st.part.phys (Y'.st.ord.entry (eoU e i)).book = Y.st.part.phys (Y.st.ord.entry i).book :=
  e.eo_book ⟨i, Finset.subset_univ _⟩

variable (hne : ∀ q, (Y.ori q).I.Nonempty) (hne' : ∀ q, (Y'.ori q).I.Nonempty)

theorem epU_grade (q : Y.st.pend.idx) :
    (Y'.st.pend.entry (epU e hne hne' q)).grade = (Y.st.pend.entry q).grade :=
  e.ep_grade ⟨q, Finset.subset_univ _, hne q⟩

theorem epU_anchor (q : Y.st.pend.idx) :
    (Y'.st.pend.entry (epU e hne hne' q)).anchor = (Y.st.pend.entry q).anchor :=
  e.ep_anchor ⟨q, Finset.subset_univ _, hne q⟩

theorem epU_weight (q : Y.st.pend.idx) :
    (Y'.st.pend.entry (epU e hne hne' q)).weight = (Y.st.pend.entry q).weight :=
  e.ep_weight ⟨q, Finset.subset_univ _, hne q⟩

theorem epU_book (q : Y.st.pend.idx) :
    Y'.st.part.phys (Y'.st.pend.entry (epU e hne hne' q)).book =
      Y.st.part.phys (Y.st.pend.entry q).book :=
  e.ep_book ⟨q, Finset.subset_univ _, hne q⟩

theorem epU_base (q : Y.st.pend.idx) :
    Y'.st.part.phys (Y'.st.pend.entry (epU e hne hne' q)).base =
      Y.st.part.phys (Y.st.pend.entry q).base :=
  e.ep_base ⟨q, Finset.subset_univ _, hne q⟩

end Old

/-! ## 2. Words over two partitions -/

section Words
variable {Pt Pt' : Partition L} {S S' A A' : Type} {Kf : S → Finset (Fin Pt.n)}
  {Kf' : S' → Finset (Fin Pt'.n)} {tb : A → Finset (Fin Pt.n)} {tb' : A' → Finset (Fin Pt'.n)}

/-- **Words of one state correspond to words of the other**: the same length, the partner seed, the
partner shells in order (total form of `I1RPWordT.locCongr`). -/
def wordCongr (eS : S ≃ S') (eA : A ≃ A') (hK : ∀ s, Pt'.phys (Kf' (eS s)) = Pt.phys (Kf s))
    (htb : ∀ a, Pt'.phys (tb' (eA a)) = Pt.phys (tb a)) : WordT S A Kf tb ≃ WordT S' A' Kf' tb' where
  toFun w := ⟨w.1, ⟨(eS w.2.1.1, fun i => eA (w.2.1.2 i)), w.2.2.1,
    (I1RPWordT.retG_transfer (hK w.2.1.1) w.2.1.2 (fun i => eA (w.2.1.2 i))
      (fun i => htb (w.2.1.2 i))).2 w.2.2.2⟩⟩
  invFun w := ⟨w.1, ⟨(eS.symm w.2.1.1, fun i => eA.symm (w.2.1.2 i)), w.2.2.1,
    (I1RPWordT.retG_transfer (tb := tb) (tb' := tb') (K := Kf (eS.symm w.2.1.1)) (K' := Kf' w.2.1.1)
      (by rw [← hK, Equiv.apply_symm_apply]) (fun i => eA.symm (w.2.1.2 i)) w.2.1.2
      (fun i => by rw [← htb, Equiv.apply_symm_apply])).1 w.2.2.2⟩⟩
  left_inv w := Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (by simp) (funext fun i => by simp))))
  right_inv w := Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (by simp) (funext fun i => by simp))))

variable (eS : S ≃ S') (eA : A ≃ A') (hK : ∀ s, Pt'.phys (Kf' (eS s)) = Pt.phys (Kf s))
  (htb : ∀ a, Pt'.phys (tb' (eA a)) = Pt.phys (tb a))

theorem wordCongr_len (w : WordT S A Kf tb) : (wordCongr eS eA hK htb w).1 = w.1 := rfl

theorem wordCongr_seed (w : WordT S A Kf tb) : (wordCongr eS eA hK htb w).2.1.1 = eS w.2.1.1 := rfl

theorem wordCongr_shell (w : WordT S A Kf tb) (i : Fin w.1) :
    (wordCongr eS eA hK htb w).2.1.2 i = eA (w.2.1.2 i) := rfl

theorem wordCongr_grade {sg : S → ℕ} {sg' : S' → ℕ} {tg : A → ℕ} {tg' : A' → ℕ}
    (hsg : ∀ s, sg' (eS s) = sg s) (htg : ∀ a, tg' (eA a) = tg a) (w : WordT S A Kf tb) :
    WordT.grade sg' tg' (wordCongr eS eA hK htb w) = WordT.grade sg tg w := by
  show sg' (eS w.2.1.1) + ∑ i, tg' (eA (w.2.1.2 i)) = sg w.2.1.1 + ∑ i, tg (w.2.1.2 i)
  rw [hsg]
  simp only [htg]

theorem wordCongr_weight {sw : S → ℝ} {sw' : S' → ℝ} {tw : A → ℝ} {tw' : A' → ℝ}
    (hsw : ∀ s, sw' (eS s) = sw s) (htw : ∀ a, tw' (eA a) = tw a) (w : WordT S A Kf tb) :
    WordT.weight sw' tw' (wordCongr eS eA hK htb w) = WordT.weight sw tw w := by
  show (2 ^ w.1 / w.1.factorial : ℝ) * sw' (eS w.2.1.1) * ∏ i, tw' (eA (w.2.1.2 i)) =
    (2 ^ w.1 / w.1.factorial : ℝ) * sw w.2.1.1 * ∏ i, tw (w.2.1.2 i)
  rw [hsw]
  simp only [htw]

theorem wordCongr_book (w : WordT S A Kf tb) :
    Pt'.phys (WordT.book (wordCongr eS eA hK htb w)) = Pt.phys (WordT.book w) := by
  show Pt'.phys (Kf' (eS w.2.1.1) ∪ univ.biUnion fun i => tb' (eA (w.2.1.2 i))) =
    Pt.phys (Kf w.2.1.1 ∪ univ.biUnion fun i => tb (w.2.1.2 i))
  rw [Pt'.phys_union, Pt.phys_union, phys_biUnion, phys_biUnion, hK]
  simp only [htb]

end Words

/-! ## 3. Selection, refusal, accepted shells -/

section Sel
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y')

theorem PCtx.hL : LocLng c.e P (UL L) (lF P Y) (lF P' Y') :=
  locLng_F c.e c.hm c.hY.book c.hY'.book c.hY.clos c.hY'.clos

theorem sel_eoU (i : Y.st.ord.idx) : eoU c.e i ∈ Weak.sel P' Y'.st ↔ i ∈ Weak.sel P Y.st :=
  sel_iff c.e c.hm c.hY.selFin c.hY'.selFin ⟨i, Finset.subset_univ _⟩

theorem short_eoU (i : Y.st.ord.idx) :
    eoU c.e i ∈ shortN P' Y'.st (lF P' Y') ↔ i ∈ shortN P Y.st (lF P Y) :=
  short_iff c.e c.hm c.hY.selFin c.hY'.selFin c.hL ⟨i, Finset.subset_univ _⟩ (Finset.subset_univ _)

/-- The refusal answers of a selected record and of its partner agree. -/
theorem lng_eoU (i : Y.st.ord.idx) (hi : i ∈ Weak.sel P Y.st) : lF P' Y' (eoU c.e i) ↔ lF P Y i :=
  c.hL ⟨i, Finset.subset_univ _⟩ hi (Finset.subset_univ _)

/-- The base of a record and of its partner are the same set of sites. -/
theorem base_eoU (i : Y.st.ord.idx) :
    Y'.st.part.phys (Weak.base Y'.st (eoU c.e i)) = Y.st.part.phys (Weak.base Y.st i) :=
  base_eq c.e c.hY.clos c.hY'.clos ⟨i, Finset.subset_univ _⟩ (Finset.subset_univ _)

/-- **The accepted shells of the two states correspond** (`I1RPAcc.eAccK` in the whole volume). -/
def eAccU : AccN P Y.st (lF P Y) ≃ AccN P' Y'.st (lF P' Y') :=
  ((Equiv.subtypeUnivEquiv
      (p := fun x : I1JPass.AccIx P Y.st (lF P Y) =>
        Y.st.part.phys (I1JRZ.tbX P Y.st (lF P Y) x) ⊆ UL L)
      (fun _ => Finset.subset_univ _)).symm.trans
    (eAccK c.e c.hm c.hY.selFin c.hY'.selFin c.hL c.hY.book c.hY'.book c.hY.clos c.hY'.clos
      (Finset.Subset.refl _))).trans
    (Equiv.subtypeUnivEquiv
      (p := fun x : I1JPass.AccIx P' Y'.st (lF P' Y') =>
        Y'.st.part.phys (I1JRZ.tbX P' Y'.st (lF P' Y') x) ⊆ UL L)
      (fun _ => Finset.subset_univ _))

/-- The principal of the partner of an accepted shell is the partner of its principal. -/
theorem eAccU_fst (x : AccN P Y.st (lF P Y)) : (eAccU c x).1.1 = eoU c.e x.1.1 := by
  obtain ⟨g, hg, t, h1, h2, h3, h4⟩ := eAccK_val c.e c.hm c.hY.selFin c.hY'.selFin c.hL c.hY.book
    c.hY'.book c.hY.clos c.hY'.clos (Finset.Subset.refl _) ⟨x, Finset.subset_univ _⟩
  have hg' : g = ⟨x.1.1, Finset.subset_univ _⟩ := Subtype.ext h1.symm
  rw [hg'] at h3
  exact h3

/-- Grade, weight and booking (as sites) of an accepted shell and of its partner agree. -/
theorem eAccU_data (x : AccN P Y.st (lF P Y)) :
    tgN P' Y'.st (lF P' Y') (eAccU c x) = tgN P Y.st (lF P Y) x ∧
      twN P' Y'.st (lF P' Y') (eAccU c x) = twN P Y.st (lF P Y) x ∧
      Y'.st.part.phys (tbN P' Y'.st (lF P' Y') (eAccU c x)) =
        Y.st.part.phys (tbN P Y.st (lF P Y) x) :=
  eAccK_data c.e c.hm c.hY.selFin c.hY'.selFin c.hL c.hY.book c.hY'.book c.hY.clos c.hY'.clos
    (Finset.Subset.refl _) ⟨x, Finset.subset_univ _⟩

/-- The weight of a residual and of the partner's residual agree. -/
theorem RwN_eoU (i : Y.st.ord.idx) (hi : i ∈ Weak.sel P Y.st) :
    RwN P' Y'.st (lF P' Y') (eoU c.e i) = RwN P Y.st (lF P Y) i :=
  Rweight_eq c.e c.hm c.hL ⟨i, Finset.subset_univ _⟩ hi (Finset.subset_univ _)

end Sel

/-! ## 4. The congruence of the normal forms: the descent relation -/

section Congr
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y')

/-- Selected records. -/
def eSel : SelN P Y.st ≃ SelN P' Y'.st :=
  Equiv.subtypeEquiv (eoU c.e) fun i => (sel_eoU c i).symm

/-- Unselected records. -/
def eUnsel : {i // i ∉ Weak.sel P Y.st} ≃ {i // i ∉ Weak.sel P' Y'.st} :=
  Equiv.subtypeEquiv (eoU c.e) fun i => not_congr (sel_eoU c i).symm

theorem oValid_iff (s : Y.st.ord.idx × Weak.SeedKind) :
    OValid P Y.st (lF P Y) s ↔ OValid P' Y'.st (lF P' Y') (eoU c.e s.1, s.2) := by
  rcases s with ⟨i, κ⟩
  cases κ
  · exact not_congr (sel_eoU c i).symm
  · exact (short_eoU c i).symm
  · exact (short_eoU c i).symm
  · exact Iff.rfl
  · exact Iff.rfl

/-- Seeds of ordinary words: the partner record, the same kind. -/
def eOS : OSeedN P Y.st (lF P Y) ≃ OSeedN P' Y'.st (lF P' Y') :=
  Equiv.subtypeEquiv (Equiv.prodCongr (eoU c.e) (Equiv.refl Weak.SeedKind)) (oValid_iff c)

/-- **Atoms of the pass, in normal form**: an old atom ↦ its partner; the promoted atom of a short
principal ↦ the promoted atom of the partner principal. -/
def cA : AIdxN P Y.st (lF P Y) ≃ AIdxN P' Y'.st (lF P' Y') :=
  Equiv.sumCongr (eaU c.e) (Equiv.subtypeEquiv (eoU c.e) fun i => (short_eoU c i).symm)

/-- **Ordinary records of the pass, in normal form**: an unselected record ↦ its partner; an ordinary
word ↦ the word of the same length over the partner seed (same kind) and the partner shells. -/
def cO : OIdxN P Y.st (lF P Y) ≃ OIdxN P' Y'.st (lF P' Y') :=
  Equiv.sumCongr (eUnsel c)
    (wordCongr (eOS c) (eAccU c) (fun s => eoU_book c.e s.1.1) (fun a => (eAccU_data c a).2.2))

/-- **Pending records of the pass, in normal form**: an old pending record ↦ its partner; the residual
of a selected principal ↦ the residual of the partner principal; a word of an old pending record, or
of a residual (the `R`-words and the (ZN) words together), ↦ the word of the same length over the
partner seed and the partner shells. -/
def cP : PIdxN P Y.st (lF P Y) ≃ PIdxN P' Y'.st (lF P' Y') :=
  Equiv.sumCongr
    (Equiv.sumCongr (epU c.e c.hne c.hne')
      (Equiv.sumCongr (eSel c)
        (wordCongr (epU c.e c.hne c.hne') (eAccU c) (fun q => epU_base c.e c.hne c.hne' q)
          (fun a => (eAccU_data c a).2.2))))
    (wordCongr (eSel c) (eAccU c) (fun i => base_eoU c i.1) (fun a => (eAccU_data c a).2.2))

/-! The action, item by item (all by definition). -/

theorem cA_inl (j : Y.st.aIdx) : cA c (Sum.inl j) = Sum.inl (eaU c.e j) := rfl

theorem cA_inr (i : {i // i ∈ shortN P Y.st (lF P Y)}) :
    ∃ h, cA c (Sum.inr i) = Sum.inr ⟨eoU c.e i.1, h⟩ := ⟨_, rfl⟩

theorem cO_inl (i : {i // i ∉ Weak.sel P Y.st}) : cO c (Sum.inl i) = Sum.inl (eUnsel c i) := rfl

theorem cO_word (v : OWordN P Y.st (lF P Y)) :
    cO c (Sum.inr v) = Sum.inr (wordCongr (eOS c) (eAccU c) (fun s => eoU_book c.e s.1.1)
      (fun a => (eAccU_data c a).2.2) v) := rfl

theorem cP_old (q : Y.st.pend.idx) :
    cP c (Sum.inl (Sum.inl q)) = Sum.inl (Sum.inl (epU c.e c.hne c.hne' q)) := rfl

theorem cP_res (i : SelN P Y.st) :
    cP c (Sum.inl (Sum.inr (Sum.inl i))) = Sum.inl (Sum.inr (Sum.inl (eSel c i))) := rfl

theorem cP_qword (w : QWordN P Y.st (lF P Y)) :
    cP c (Sum.inl (Sum.inr (Sum.inr w))) = Sum.inl (Sum.inr (Sum.inr
      (wordCongr (epU c.e c.hne c.hne') (eAccU c) (fun q => epU_base c.e c.hne c.hne' q)
        (fun a => (eAccU_data c a).2.2) w))) := rfl

theorem cP_pwd (v : PWDN P Y.st (lF P Y)) :
    cP c (Sum.inr v) = Sum.inr (wordCongr (eSel c) (eAccU c) (fun i => base_eoU c i.1)
      (fun a => (eAccU_data c a).2.2) v) := rfl

/-! The metadata. -/

theorem aKindN_cA (n : AIdxN P Y.st (lF P Y)) :
    aKindN P' Y'.st (lF P' Y') (cA c n) = aKindN P Y.st (lF P Y) n := by
  rcases n with j | i
  · exact c.e.ea_kind ⟨j, Finset.subset_univ _⟩
  · show eraseρ (AtomKind.pos (Y'.st.ord.entry (eoU c.e i.1)).grade
        (Y'.st.ord.entry (eoU c.e i.1)).anchor (Y'.st.ord.entry (eoU c.e i.1)).weight
        (Y'.st.part.phys (Y'.st.ord.entry (eoU c.e i.1)).book)) =
      eraseρ (AtomKind.pos (Y.st.ord.entry i.1).grade (Y.st.ord.entry i.1).anchor
        (Y.st.ord.entry i.1).weight (Y.st.part.phys (Y.st.ord.entry i.1).book))
    rw [eoU_grade, eoU_anchor, eoU_weight, eoU_book]

theorem aBookN_cA (n : AIdxN P Y.st (lF P Y)) :
    Y'.st.part.phys (aBookN P' Y'.st (lF P' Y') (cA c n)) =
      Y.st.part.phys (aBookN P Y.st (lF P Y) n) := by
  rcases n with j | i
  · exact c.e.ea_book ⟨j, Finset.subset_univ _⟩
  · exact eoU_book c.e i.1

theorem oswN_eOS (s : OSeedN P Y.st (lF P Y)) :
    oswN P' Y'.st (lF P' Y') (eOS c s) = oswN P Y.st (lF P Y) s := by
  rcases s with ⟨⟨i, κ⟩, hv⟩
  cases κ
  · exact eoU_weight c.e i
  · exact eoU_weight c.e i
  · exact congrArg (fun w : ℝ => 2 * w) (eoU_weight c.e i)
  · exact eoU_weight c.e i
  · exact eoU_weight c.e i

theorem oGradeN_cO (n : OIdxN P Y.st (lF P Y)) :
    oGradeN P' Y'.st (lF P' Y') (cO c n) = oGradeN P Y.st (lF P Y) n := by
  rcases n with i | v
  · exact eoU_grade c.e i.1
  · exact wordCongr_grade (eOS c) (eAccU c) _ _
      (sg := fun s : OSeedN P Y.st (lF P Y) => (Y.st.ord.entry s.1.1).grade)
      (sg' := fun s : OSeedN P' Y'.st (lF P' Y') => (Y'.st.ord.entry s.1.1).grade)
      (tg := tgN P Y.st (lF P Y)) (tg' := tgN P' Y'.st (lF P' Y'))
      (fun s => eoU_grade c.e s.1.1) (fun a => (eAccU_data c a).1) v

theorem oAnchorN_cO (n : OIdxN P Y.st (lF P Y)) :
    oAnchorN P' Y'.st (lF P' Y') (cO c n) = oAnchorN P Y.st (lF P Y) n := by
  rcases n with i | v
  · exact eoU_anchor c.e i.1
  · exact eoU_anchor c.e v.2.1.1.1.1

theorem oWeightN_cO (n : OIdxN P Y.st (lF P Y)) :
    oWeightN P' Y'.st (lF P' Y') (cO c n) = oWeightN P Y.st (lF P Y) n := by
  rcases n with i | v
  · exact eoU_weight c.e i.1
  · exact wordCongr_weight (eOS c) (eAccU c) _ _
      (sw := oswN P Y.st (lF P Y)) (sw' := oswN P' Y'.st (lF P' Y'))
      (tw := twN P Y.st (lF P Y)) (tw' := twN P' Y'.st (lF P' Y'))
      (oswN_eOS c) (fun a => (eAccU_data c a).2.1) v

theorem oBookN_cO (n : OIdxN P Y.st (lF P Y)) :
    Y'.st.part.phys (oBookN P' Y'.st (lF P' Y') (cO c n)) =
      Y.st.part.phys (oBookN P Y.st (lF P Y) n) := by
  rcases n with i | v
  · exact eoU_book c.e i.1
  · exact wordCongr_book (eOS c) (eAccU c) _ _ v

theorem pGradeN_cP (n : PIdxN P Y.st (lF P Y)) :
    pGradeN P' Y'.st (lF P' Y') (cP c n) = pGradeN P Y.st (lF P Y) n := by
  rcases n with (q | i | w) | v
  · exact epU_grade c.e c.hne c.hne' q
  · exact eoU_grade c.e i.1
  · exact wordCongr_grade (epU c.e c.hne c.hne') (eAccU c) _ _
      (sg := fun q : Y.st.pend.idx => (Y.st.pend.entry q).grade)
      (sg' := fun q : Y'.st.pend.idx => (Y'.st.pend.entry q).grade)
      (tg := tgN P Y.st (lF P Y)) (tg' := tgN P' Y'.st (lF P' Y'))
      (fun q => epU_grade c.e c.hne c.hne' q) (fun a => (eAccU_data c a).1) w
  · exact wordCongr_grade (eSel c) (eAccU c) _ _
      (sg := fun i : SelN P Y.st => (Y.st.ord.entry i.1).grade)
      (sg' := fun i : SelN P' Y'.st => (Y'.st.ord.entry i.1).grade)
      (tg := tgN P Y.st (lF P Y)) (tg' := tgN P' Y'.st (lF P' Y'))
      (fun i => eoU_grade c.e i.1) (fun a => (eAccU_data c a).1) v

theorem pAnchorN_cP (n : PIdxN P Y.st (lF P Y)) :
    pAnchorN P' Y'.st (lF P' Y') (cP c n) = pAnchorN P Y.st (lF P Y) n := by
  rcases n with (q | i | w) | v
  · exact epU_anchor c.e c.hne c.hne' q
  · exact eoU_anchor c.e i.1
  · exact epU_anchor c.e c.hne c.hne' w.2.1.1
  · exact eoU_anchor c.e v.2.1.1.1

theorem pWeightN_cP (n : PIdxN P Y.st (lF P Y)) :
    pWeightN P' Y'.st (lF P' Y') (cP c n) = pWeightN P Y.st (lF P Y) n := by
  rcases n with (q | i | w) | v
  · exact epU_weight c.e c.hne c.hne' q
  · exact RwN_eoU c i.1 i.2
  · exact wordCongr_weight (epU c.e c.hne c.hne') (eAccU c) _ _
      (sw := fun q : Y.st.pend.idx => (Y.st.pend.entry q).weight)
      (sw' := fun q : Y'.st.pend.idx => (Y'.st.pend.entry q).weight)
      (tw := twN P Y.st (lF P Y)) (tw' := twN P' Y'.st (lF P' Y'))
      (fun q => epU_weight c.e c.hne c.hne' q) (fun a => (eAccU_data c a).2.1) w
  · exact wordCongr_weight (eSel c) (eAccU c) _ _
      (sw := fun i : SelN P Y.st => RwN P Y.st (lF P Y) i.1)
      (sw' := fun i : SelN P' Y'.st => RwN P' Y'.st (lF P' Y') i.1)
      (tw := twN P Y.st (lF P Y)) (tw' := twN P' Y'.st (lF P' Y'))
      (fun i => RwN_eoU c i.1 i.2) (fun a => (eAccU_data c a).2.1) v

theorem pBookN_cP (n : PIdxN P Y.st (lF P Y)) :
    Y'.st.part.phys (pBookN P' Y'.st (lF P' Y') (cP c n)) =
      Y.st.part.phys (pBookN P Y.st (lF P Y) n) := by
  rcases n with (q | i | w) | v
  · exact epU_book c.e c.hne c.hne' q
  · exact eoU_book c.e i.1
  · exact wordCongr_book (epU c.e c.hne c.hne') (eAccU c) _ _ w
  · exact wordCongr_book (eSel c) (eAccU c) _ _ v

theorem pBaseN_cP (n : PIdxN P Y.st (lF P Y)) :
    Y'.st.part.phys (pBaseN P' Y'.st (lF P' Y') (cP c n)) =
      Y.st.part.phys (pBaseN P Y.st (lF P Y) n) := by
  rcases n with (q | i | w) | v
  · exact epU_base c.e c.hne c.hne' q
  · exact base_eoU c i.1
  · exact wordCongr_book (epU c.e c.hne c.hne') (eAccU c) _ _ w
  · exact wordCongr_book (eSel c) (eAccU c) _ _ v

/-- The origin interval of a pending record of the pass and of its partner agree. -/
theorem gIN_pOrigN_cP (n : PIdxN P Y.st (lF P Y)) :
    gIN P' Y' (pOrigN P' Y' (lF P' Y') (cP c n)) = gIN P Y (pOrigN P Y (lF P Y) n) := by
  rcases n with (q | i | w) | v
  · exact oriI_epU c.e c.hne c.hne' q
  · exact base_eoU c i.1
  · exact oriI_epU c.e c.hne c.hne' w.2.1.1
  · exact base_eoU c v.2.1.1.1

end Congr

/-! ## 5. The correspondence of the two outputs -/

section Iso
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st)
  (π' : I1WPass.Prim Y'.st)

/-- The atoms of the two outputs. -/
def eaN : ASub (UL L) (PX.FC.cpassC P Y π (lF P Y)) ≃ ASub (UL L) (PX.FC.cpassC P' Y' π' (lF P' Y')) :=
  subU ((atomE P Y (lF P Y) π).trans ((cA c).trans (atomE P' Y' (lF P' Y') π').symm))
    (fun _ => Finset.subset_univ _) (fun _ => Finset.subset_univ _)

theorem eaN_spec (x : ASub (UL L) (PX.FC.cpassC P Y π (lF P Y))) :
    atomE P' Y' (lF P' Y') π' (eaN c π π' x).1 = cA c (atomE P Y (lF P Y) π x.1) :=
  Equiv.apply_symm_apply _ _

/-- The ordinary records of the two outputs. -/
def eoN : OSub (UL L) (PX.FC.cpassC P Y π (lF P Y)) ≃ OSub (UL L) (PX.FC.cpassC P' Y' π' (lF P' Y')) :=
  subU ((ordE P Y (lF P Y) π).trans ((cO c).trans (ordE P' Y' (lF P' Y') π').symm))
    (fun _ => Finset.subset_univ _) (fun _ => Finset.subset_univ _)

theorem eoN_spec (x : OSub (UL L) (PX.FC.cpassC P Y π (lF P Y))) :
    ordE P' Y' (lF P' Y') π' (eoN c π π' x).1 = cO c (ordE P Y (lF P Y) π x.1) :=
  Equiv.apply_symm_apply _ _

/-- The total equivalence of the pending records of the two outputs. -/
def epT : (PX.FC.cpassC P Y π (lF P Y)).st.pend.idx ≃ (PX.FC.cpassC P' Y' π' (lF P' Y')).st.pend.idx :=
  (pendE P Y (lF P Y) π).trans ((cP c).trans (pendE P' Y' (lF P' Y') π').symm)

theorem epT_spec (x : (PX.FC.cpassC P Y π (lF P Y)).st.pend.idx) :
    pendE P' Y' (lF P' Y') π' (epT c π π' x) = cP c (pendE P Y (lF P Y) π x) :=
  Equiv.apply_symm_apply _ _

theorem oriI_epT (x : (PX.FC.cpassC P Y π (lF P Y)).st.pend.idx) :
    ((PX.FC.cpassC P' Y' π' (lF P' Y')).ori (epT c π π' x)).I =
      ((PX.FC.cpassC P Y π (lF P Y)).ori x).I := by
  rw [oriI_pendE, oriI_pendE, epT_spec, gIN_pOrigN_cP]

/-- The pending records of the two outputs (those with nonempty origin interval). -/
def epN : PSub (UL L) (PX.FC.cpassC P Y π (lF P Y)) ≃ PSub (UL L) (PX.FC.cpassC P' Y' π' (lF P' Y')) :=
  Equiv.subtypeEquiv (epT c π π') fun x =>
    ⟨fun h => ⟨Finset.subset_univ _, by rw [oriI_epT]; exact h.2⟩,
      fun h => ⟨Finset.subset_univ _, by rw [← oriI_epT c π π' x]; exact h.2⟩⟩

theorem epN_spec (x : PSub (UL L) (PX.FC.cpassC P Y π (lF P Y))) :
    pendE P' Y' (lF P' Y') π' (epN c π π' x).1 = cP c (pendE P Y (lF P Y) π x.1) :=
  epT_spec c π π' x.1

/-- The origins of the two outputs: old origins by the correspondence, the origin of a selected
principal to the origin of the partner principal. -/
def egN : GSub (UL L) (PX.FC.cpassC P Y π (lF P Y)) ≃ GSub (UL L) (PX.FC.cpassC P' Y' π' (lF P' Y')) :=
  I1RLStepAux.sumDom
    (p := fun o => ((PX.FC.cpassC P Y π (lF P Y)).geo.origin o).I ⊆ UL L ∧
      ((PX.FC.cpassC P Y π (lF P Y)).geo.origin o).I.Nonempty)
    (p' := fun o => ((PX.FC.cpassC P' Y' π' (lF P' Y')).geo.origin o).I ⊆ UL L ∧
      ((PX.FC.cpassC P' Y' π' (lF P' Y')).geo.origin o).I.Nonempty)
    c.e.eg
    (Equiv.subtypeEquiv (eSel c) fun i => by
      show (Y.st.part.phys (Weak.base Y.st i.1) ⊆ UL L ∧ (Y.st.part.phys (Weak.base Y.st i.1)).Nonempty) ↔
        (Y'.st.part.phys (Weak.base Y'.st (eoU c.e i.1)) ⊆ UL L ∧
          (Y'.st.part.phys (Weak.base Y'.st (eoU c.e i.1))).Nonempty)
      rw [base_eoU])

/-- The origin of the partner of a pending record is the partner of its origin. -/
theorem egN_orig (g : GSub (UL L) (PX.FC.cpassC P Y π (lF P Y))) (n : PIdxN P Y.st (lF P Y))
    (hn : g.1 = pOrigN P Y (lF P Y) n) :
    (egN c π π' g).1 = pOrigN P' Y' (lF P' Y') (cP c n) := by
  obtain ⟨o, ho⟩ := g
  rcases n with (q | i | w) | v
  · obtain rfl : o = Sum.inl (Y.orig q) := hn
    exact congrArg Sum.inl (orig_epU c.e c.hne c.hne' q).symm
  · obtain rfl : o = Sum.inr i := hn
    rfl
  · obtain rfl : o = Sum.inl (Y.orig w.2.1.1) := hn
    exact congrArg Sum.inl (orig_epU c.e c.hne c.hne' w.2.1.1).symm
  · obtain rfl : o = Sum.inr v.2.1.1 := hn
    rfl

/-- **The correspondence of one completed pass, built on the normal form**: two states with the same
names in the whole volume have, after `PX.FC.cpassC` with ANY primitives and the (f3) refusal, the same
names in the whole volume, and the correspondence is `cA`, `cO`, `cP` in normal form. -/
def passIsoN : LocIso (UL L) (PX.FC.cpassC P Y π (lF P Y)) (PX.FC.cpassC P' Y' π' (lF P' Y')) where
  k_eq := c.e.k_eq
  cells := c.e.cells
  plus := c.e.plus
  ea := eaN c π π'
  ea_kind := fun x => by rw [kind_atomE, kind_atomE, eaN_spec, aKindN_cA]
  ea_book := fun x => by rw [book_atomE, book_atomE, eaN_spec, aBookN_cA]
  eo := eoN c π π'
  eo_grade := fun x => by rw [grade_ordE, grade_ordE, eoN_spec, oGradeN_cO]
  eo_anchor := fun x => by rw [anchor_ordE, anchor_ordE, eoN_spec, oAnchorN_cO]
  eo_weight := fun x => by rw [weight_ordE, weight_ordE, eoN_spec, oWeightN_cO]
  eo_book := fun x => by rw [book_ordE, book_ordE, eoN_spec, oBookN_cO]
  ep := epN c π π'
  ep_grade := fun x => by rw [grade_pendE, grade_pendE, epN_spec, pGradeN_cP]
  ep_anchor := fun x => by rw [anchor_pendE, anchor_pendE, epN_spec, pAnchorN_cP]
  ep_weight := fun x => by rw [weight_pendE, weight_pendE, epN_spec, pWeightN_cP]
  ep_book := fun x => by rw [book_pendE, book_pendE, epN_spec, pBookN_cP]
  ep_base := fun x => by rw [base_pendE, base_pendE, epN_spec, pBaseN_cP]
  eg := egN c π π'
  eg_I := by
    rintro ⟨o | i, ho⟩
    · exact c.e.eg_I ⟨o, ho⟩
    · exact base_eoU c i.1
  eg_n := by
    rintro ⟨o | i, ho⟩
    · exact c.e.eg_n ⟨o, ho⟩
    · exact eoU_grade c.e i.1
  eg_live := by
    rintro ⟨o | i, ho⟩
    · exact c.e.eg_live ⟨o, ho⟩
    · rfl
  ep_orig := fun x => Subtype.ext
    ((egN_orig c π π' (PSub.orig x) (pendE P Y (lF P Y) π x.1) (orig_pendE P Y (lF P Y) π x.1)).trans
      (by rw [← epN_spec c π π' x]; exact (orig_pendE P' Y' (lF P' Y') π' (epN c π π' x).1).symm))

theorem passIsoN_ea (x : ASub (UL L) (PX.FC.cpassC P Y π (lF P Y))) :
    atomE P' Y' (lF P' Y') π' ((passIsoN c π π').ea x).1 = cA c (atomE P Y (lF P Y) π x.1) :=
  eaN_spec c π π' x

theorem passIsoN_eo (x : OSub (UL L) (PX.FC.cpassC P Y π (lF P Y))) :
    ordE P' Y' (lF P' Y') π' ((passIsoN c π π').eo x).1 = cO c (ordE P Y (lF P Y) π x.1) :=
  eoN_spec c π π' x

theorem passIsoN_ep (x : PSub (UL L) (PX.FC.cpassC P Y π (lF P Y))) :
    pendE P' Y' (lF P' Y') π' ((passIsoN c π π').ep x).1 = cP c (pendE P Y (lF P Y) π x.1) :=
  epN_spec c π π' x

end Iso

end QUNv
