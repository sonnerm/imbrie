import imbrie.I1QWord
import imbrie.I1RLDefs
import imbrie.I1WPass
import imbrie.QLRun
import imbrie.QULocNF

/-! # QULocPass · locality of the gated split for one weak pass

Round QA, worker QULoc (EXB's open item; upstream LOCRUN's open item 1; log `QU_LOC_log.md`).

**The pass-level transfer.** Two completed passes on the same state, `FC.cpassC P Y π lng` and
`FC.cpassC P Y π' lng`, with any primitives:
* `passIso`: they have the same names inside EVERY `K` (`I1RLDefs.LocIso K`), with no hypothesis: through
  the normal forms of `QULocNF` (the metadata of every name do not read the primitives once the
  `R`-words and the (ZN) words are taken together);
* `passVal`: the values agree (`ValAgree`) as soon as the primitives agree (`AgreeAt`: split `gd` and the
  accepted shells `A_t`) at every record whose booking lies in `K`;
* **`locEq_cpassC`**: hence `QLRun.LocEq K`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL PX PX.PW

namespace QULocPass

open I1WPass (Prim)
open I1QWord I1RLDefs QULocNF

variable {L : ℕ}

/-! ## 1. Equivalences of subtypes through a normal form -/

section Gen
variable {I I' N : Type} (ν : I ≃ N) (ν' : I' ≃ N) {p : I → Prop} {p' : I' → Prop} (pN : N → Prop)
  (hp : ∀ i, p i ↔ pN (ν i)) (hp' : ∀ i', p' i' ↔ pN (ν' i'))

/-- Two index types with one normal form: the names with a normal property correspond. -/
def nfEquiv : {i // p i} ≃ {i' // p' i'} :=
  Equiv.subtypeEquiv (ν.trans ν'.symm) fun i => by
    rw [hp, hp', Equiv.trans_apply, Equiv.apply_symm_apply]

theorem nfEquiv_spec (i : {i // p i}) : ν' (nfEquiv ν ν' pN hp hp' i).1 = ν i.1 := by
  show ν' ((ν.trans ν'.symm) i.1) = ν i.1
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]

end Gen

/-! ## 2. The names of two completed passes on one state -/

section Iso
variable (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) (π π' : Prim Y.st) (K : Finset (Fin L))

def eaE : ASub K (PX.FC.cpassC P Y π lng) ≃ ASub K (PX.FC.cpassC P Y π' lng) :=
  nfEquiv (atomE P Y lng π) (atomE P Y lng π') (fun n => aSuppN P Y lng n ⊆ K)
    (fun x => by rw [aSupp_atomE]) (fun x => by rw [aSupp_atomE])

theorem eaE_spec (x : ASub K (PX.FC.cpassC P Y π lng)) :
    atomE P Y lng π' (eaE P Y lng π π' K x).1 = atomE P Y lng π x.1 :=
  nfEquiv_spec _ _ _ _ _ x

def eoE : OSub K (PX.FC.cpassC P Y π lng) ≃ OSub K (PX.FC.cpassC P Y π' lng) :=
  nfEquiv (ordE P Y lng π) (ordE P Y lng π') (fun n => oSuppN P Y lng n ⊆ K)
    (fun x => by rw [oSupp_ordE]) (fun x => by rw [oSupp_ordE])

theorem eoE_spec (x : OSub K (PX.FC.cpassC P Y π lng)) :
    ordE P Y lng π' (eoE P Y lng π π' K x).1 = ordE P Y lng π x.1 :=
  nfEquiv_spec _ _ _ _ _ x

def epE : PSub K (PX.FC.cpassC P Y π lng) ≃ PSub K (PX.FC.cpassC P Y π' lng) :=
  nfEquiv (pendE P Y lng π) (pendE P Y lng π')
    (fun n => pSuppN P Y lng n ⊆ K ∧ (gIN P Y (pOrigN P Y lng n)).Nonempty)
    (fun x => by rw [pSupp_pendE, oriI_pendE]) (fun x => by rw [pSupp_pendE, oriI_pendE])

theorem epE_spec (x : PSub K (PX.FC.cpassC P Y π lng)) :
    pendE P Y lng π' (epE P Y lng π π' K x).1 = pendE P Y lng π x.1 :=
  nfEquiv_spec _ _ _ _ _ x

def egE : GSub K (PX.FC.cpassC P Y π lng) ≃ GSub K (PX.FC.cpassC P Y π' lng) :=
  nfEquiv (geoE P Y lng π) (geoE P Y lng π') (fun n => gIN P Y n ⊆ K ∧ (gIN P Y n).Nonempty)
    (fun o => by rw [I_geoE]) (fun o => by rw [I_geoE])

theorem egE_spec (x : GSub K (PX.FC.cpassC P Y π lng)) :
    geoE P Y lng π' (egE P Y lng π π' K x).1 = geoE P Y lng π x.1 :=
  nfEquiv_spec _ _ _ _ _ x

/-- **Two completed passes on one state have the same names inside every `K`** (no hypothesis on the
primitives: the metadata of the pass do not read them). -/
def passIso : LocIso K (PX.FC.cpassC P Y π lng) (PX.FC.cpassC P Y π' lng) where
  k_eq := (k_eq P Y lng π').trans (k_eq P Y lng π).symm
  cells := fun S hS b => (cells_eq P Y lng π K S hS b).trans (cells_eq P Y lng π' K S hS b).symm
  plus := fun i _ => (plus_eq P Y lng π' i).trans (plus_eq P Y lng π i).symm
  ea := eaE P Y lng π π' K
  ea_kind := fun j => by
    rw [kind_atomE, kind_atomE]
    exact congrArg (aKindN P Y.st lng) (eaE_spec P Y lng π π' K j)
  ea_book := fun j => by
    rw [book_atomE, book_atomE]
    exact congrArg (fun n => Y.st.part.phys (aBookN P Y.st lng n)) (eaE_spec P Y lng π π' K j)
  eo := eoE P Y lng π π' K
  eo_grade := fun i => by
    rw [grade_ordE, grade_ordE]
    exact congrArg (oGradeN P Y.st lng) (eoE_spec P Y lng π π' K i)
  eo_anchor := fun i => by
    rw [anchor_ordE, anchor_ordE]
    exact congrArg (oAnchorN P Y.st lng) (eoE_spec P Y lng π π' K i)
  eo_weight := fun i => by
    rw [weight_ordE, weight_ordE]
    exact congrArg (oWeightN P Y.st lng) (eoE_spec P Y lng π π' K i)
  eo_book := fun i => by
    rw [book_ordE, book_ordE]
    exact congrArg (fun n => Y.st.part.phys (oBookN P Y.st lng n)) (eoE_spec P Y lng π π' K i)
  ep := epE P Y lng π π' K
  ep_grade := fun q => by
    rw [grade_pendE, grade_pendE]
    exact congrArg (pGradeN P Y.st lng) (epE_spec P Y lng π π' K q)
  ep_anchor := fun q => by
    rw [anchor_pendE, anchor_pendE]
    exact congrArg (pAnchorN P Y.st lng) (epE_spec P Y lng π π' K q)
  ep_weight := fun q => by
    rw [weight_pendE, weight_pendE]
    exact congrArg (pWeightN P Y.st lng) (epE_spec P Y lng π π' K q)
  ep_book := fun q => by
    rw [book_pendE, book_pendE]
    exact congrArg (fun n => Y.st.part.phys (pBookN P Y.st lng n)) (epE_spec P Y lng π π' K q)
  ep_base := fun q => by
    rw [base_pendE, base_pendE]
    exact congrArg (fun n => Y.st.part.phys (pBaseN P Y.st lng n)) (epE_spec P Y lng π π' K q)
  eg := egE P Y lng π π' K
  eg_I := fun o => by
    rw [I_geoE, I_geoE]
    exact congrArg (gIN P Y) (egE_spec P Y lng π π' K o)
  eg_n := fun o => by
    rw [n_geoE, n_geoE]
    exact congrArg (gNN P Y) (egE_spec P Y lng π π' K o)
  eg_live := fun o => by
    rw [live_geoE, live_geoE]
    exact congrArg (gLiveN P Y) (egE_spec P Y lng π π' K o)
  ep_orig := fun q => by
    apply Subtype.ext
    apply (geoE P Y lng π').injective
    have h1 := egE_spec P Y lng π π' K (PSub.orig q)
    have h3 := orig_pendE P Y lng π q.1
    have h4 := orig_pendE P Y lng π' (epE P Y lng π π' K q).1
    rw [epE_spec] at h4
    exact h1.trans (h3.trans h4.symm)

end Iso

/-! ## 3. The values -/

section Agree
variable (P : Params) (X : State L) (π π' : Prim X)

/-- **`π` and `π'` agree at the record `i`**: the split, and every accepted shell. -/
def AgreeAt (i : X.ord.idx) : Prop :=
  π.gd i = π'.gd i ∧ ∀ t ∈ Weak.acc P X i, π.A i t = π'.A i t

theorem Ahat_congr {i : X.ord.idx} {t : ShellIx X.aIdx} (h : π.A i t = π'.A i t) :
    I1WPass.Ahat P X π i t = I1WPass.Ahat P X π' i t := by
  unfold I1WPass.Ahat I1WPass.cap
  rw [h]

theorem Aghat_congr {i : X.ord.idx} (h : ∀ t ∈ Weak.acc P X i, π.A i t = π'.A i t) :
    I1WPass.Aghat P X π i = I1WPass.Aghat P X π' i := by
  unfold I1WPass.Aghat
  exact Finset.sum_congr rfl fun t ht => Ahat_congr P X π π' (h t ht)

theorem goff_congr {i : X.ord.idx} (h : π.gd i = π'.gd i) :
    I1WPass.goff X π i = I1WPass.goff X π' i := by
  unfold I1WPass.goff
  rw [h]

theorem RN_congr (lng : X.ord.idx → Prop) {i : X.ord.idx} (h : AgreeAt P X π π' i) :
    RN P X lng π i = RN P X lng π' i := by
  unfold RN
  rw [goff_congr X π π' h.1, Aghat_congr P X π π' h.2]

theorem acc_of_mem (lng : X.ord.idx → Prop) {x : X.ord.idx × ShellIx X.aIdx}
    (hx : x ∈ accSetN P X lng) : x.2 ∈ Weak.acc P X x.1 := by
  unfold accSetN at hx
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
  exact ht

theorem nestN_congr (lng : X.ord.idx → Prop) (F₀ : Op L) {m : ℕ} (ws : Fin m → AccN P X lng)
    (h : ∀ k, AgreeAt P X π π' (ws k).1.1) :
    nestN P X lng π F₀ ws = nestN P X lng π' F₀ ws := by
  unfold nestN
  apply List.foldl_ext
  intro Z t ht
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ht
  rw [Ahat_congr P X π π' ((h k).2 _ (acc_of_mem P X lng (ws k).2))]

end Agree

theorem book_sub_tBook (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    (X.ord.entry i).book ⊆ Weak.tBook X i t := by
  unfold Weak.tBook
  exact Finset.subset_union_left

section WordB
variable {n : ℕ} {S A : Type} {Kf : S → Finset (Fin n)} {tb : A → Finset (Fin n)}

theorem seed_sub_book (v : WordT S A Kf tb) : Kf v.2.1.1 ⊆ WordT.book v :=
  Finset.subset_union_left

theorem shell_sub_book (v : WordT S A Kf tb) (k : Fin v.1) : tb (v.2.1.2 k) ⊆ WordT.book v :=
  (Finset.subset_biUnion_of_mem (fun i => tb (v.2.1.2 i)) (Finset.mem_univ k)).trans
    Finset.subset_union_right

end WordB

section Val
variable (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) (π π' : Prim Y.st) (K : Finset (Fin L))
  (hπ : ∀ i, Y.st.part.phys (Y.st.ord.entry i).book ⊆ K → AgreeAt P Y.st π π' i)
include hπ

theorem shells_agree {S : Type} {Kf : S → Finset (Fin Y.st.part.n)}
    (v : WordT S (AccN P Y.st lng) Kf (tbN P Y.st lng)) (hv : Y.st.part.phys (WordT.book v) ⊆ K) :
    ∀ k, AgreeAt P Y.st π π' (v.2.1.2 k).1.1 := fun k =>
  hπ _ ((Y.st.part.phys_mono ((book_sub_tBook Y.st _ (v.2.1.2 k).1.2).trans
    (shell_sub_book v k))).trans hv)

theorem aOpN_eq (n : AIdxN P Y.st lng) (hn : aSuppN P Y lng n ⊆ K) :
    aOpN P Y.st lng π' n = aOpN P Y.st lng π n := by
  rcases n with j | i
  · show (Y.st.atom j).op = (Y.st.atom j).op
    rfl
  · show π'.gd i.1 = π.gd i.1
    exact ((hπ i.1 fun x hx => hn (Finset.mem_union_left _ hx)).1).symm

omit hπ in
theorem osOpN_eq (s : OSeedN P Y.st lng) (hs : AgreeAt P Y.st π π' s.1.1) :
    osOpN P Y.st lng π' s = osOpN P Y.st lng π s := by
  rcases s with ⟨⟨i, κ⟩, hv⟩
  cases κ
  · show (Y.st.ord.entry i).op = (Y.st.ord.entry i).op
    rfl
  · show π'.gd i = π.gd i
    exact hs.1.symm
  · show I1WPass.goff Y.st π' i = I1WPass.goff Y.st π i
    exact (goff_congr Y.st π π' hs.1).symm
  · show (0 : Op L) = 0
    rfl
  · show (0 : Op L) = 0
    rfl

theorem oOpN_eq (n : OIdxN P Y.st lng) (hn : oSuppN P Y lng n ⊆ K) :
    oOpN P Y.st lng π' n = oOpN P Y.st lng π n := by
  have hbk : Y.st.part.phys (oBookN P Y.st lng n) ⊆ K := (Finset.insert_subset_iff.1 hn).2
  rcases n with i | v
  · show (Y.st.ord.entry i.1).op = (Y.st.ord.entry i.1).op
    rfl
  · have hb : Y.st.part.phys (WordT.book v) ⊆ K := hbk
    have hsh := shells_agree P Y lng π π' K hπ v hb
    have hs : AgreeAt P Y.st π π' v.2.1.1.1.1 :=
      hπ _ ((Y.st.part.phys_mono (seed_sub_book v)).trans hb)
    show ((ocoefN P Y.st lng v.2.1.1 v.1 : ℝ) : ℂ) •
        nestN P Y.st lng π' (osOpN P Y.st lng π' v.2.1.1) v.2.1.2 =
      ((ocoefN P Y.st lng v.2.1.1 v.1 : ℝ) : ℂ) •
        nestN P Y.st lng π (osOpN P Y.st lng π v.2.1.1) v.2.1.2
    rw [osOpN_eq P Y lng π π' v.2.1.1 hs, nestN_congr P Y.st π π' lng _ v.2.1.2 hsh]

theorem pOpN_eq (n : PIdxN P Y.st lng) (hn : pSuppN P Y lng n ⊆ K) :
    pOpN P Y.st lng π' n = pOpN P Y.st lng π n := by
  have hbk : Y.st.part.phys (pBookN P Y.st lng n) ⊆ K := fun x hx =>
    hn (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  rcases n with ((q | i | w) | v)
  · show (Y.st.pend.entry q).op = (Y.st.pend.entry q).op
    rfl
  · show RN P Y.st lng π' i.1 = RN P Y.st lng π i.1
    exact (RN_congr P Y.st π π' lng (hπ i.1 hbk)).symm
  · have hb : Y.st.part.phys (WordT.book w) ⊆ K := hbk
    have hsh := shells_agree P Y lng π π' K hπ w hb
    show ((((1 : ℝ) / w.1.factorial : ℝ) : ℂ)) • nestN P Y.st lng π' (Y.st.pend.entry w.2.1.1).op w.2.1.2 =
      ((((1 : ℝ) / w.1.factorial : ℝ) : ℂ)) • nestN P Y.st lng π (Y.st.pend.entry w.2.1.1).op w.2.1.2
    rw [nestN_congr P Y.st π π' lng _ w.2.1.2 hsh]
  · have hb : Y.st.part.phys (WordT.book v) ⊆ K := hbk
    have hsh := shells_agree P Y lng π π' K hπ v hb
    have hs : AgreeAt P Y.st π π' v.2.1.1.1 :=
      hπ _ ((Y.st.part.phys_mono ((PX.WeakB.book_sub_base v.2.1.1.1).trans (seed_sub_book v))).trans hb)
    show ((if lng v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial : ℝ) : ℂ) •
        nestN P Y.st lng π' (RN P Y.st lng π' v.2.1.1.1) v.2.1.2 =
      ((if lng v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial : ℝ) : ℂ) •
        nestN P Y.st lng π (RN P Y.st lng π v.2.1.1.1) v.2.1.2
    rw [RN_congr P Y.st π π' lng hs, nestN_congr P Y.st π π' lng _ v.2.1.2 hsh]

/-- **The values of two completed passes agree inside `K`** when the primitives agree at every record
booked inside `K`. -/
theorem passVal : I1RPVal.ValAgree (passIso P Y lng π π' K) where
  atom := fun x => by
    show ((PX.FC.cpassC P Y π' lng).st.atom (eaE P Y lng π π' K x).1).op =
      ((PX.FC.cpassC P Y π lng).st.atom x.1).op
    rw [op_atomE, op_atomE, eaE_spec]
    have hx := x.2
    rw [aSupp_atomE] at hx
    exact aOpN_eq P Y lng π π' K hπ _ hx
  ord := fun i => by
    show ((PX.FC.cpassC P Y π' lng).st.ord.entry (eoE P Y lng π π' K i).1).op =
      ((PX.FC.cpassC P Y π lng).st.ord.entry i.1).op
    rw [op_ordE, op_ordE, eoE_spec]
    have hi := i.2
    rw [oSupp_ordE] at hi
    exact oOpN_eq P Y lng π π' K hπ _ hi
  pend := fun q => by
    show ((PX.FC.cpassC P Y π' lng).st.pend.entry (epE P Y lng π π' K q).1).op =
      ((PX.FC.cpassC P Y π lng).st.pend.entry q.1).op
    rw [op_pendE, op_pendE, epE_spec]
    have hq := q.2.1
    rw [pSupp_pendE] at hq
    exact pOpN_eq P Y lng π π' K hπ _ hq

/-- **The pass-level transfer**: two completed passes on one state whose primitives agree at the
records booked inside `K` have the same names and values inside `K`. -/
theorem locEq_cpassC : QLRun.LocEq K (PX.FC.cpassC P Y π lng) (PX.FC.cpassC P Y π' lng) :=
  ⟨passIso P Y lng π π' K, passVal P Y lng π π' K hπ⟩

end Val

end QULocPass
