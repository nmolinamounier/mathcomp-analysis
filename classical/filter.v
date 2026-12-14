(* mathcomp analysis (c) 2026 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import boot order algebra finmap.
From mathcomp Require Import boolp classical_sets functions wochoice
  cardinality fsbigop set_interval.

(**md**************************************************************************)
(* # Filters                                                                  *)
(*                                                                            *)
(* The theory of (powerset) filters and tools for manipulating them.          *)
(* This file introduces convergence for filters. It also provides the         *)
(* interface of filtered types for associating a "canonical filter" to each   *)
(* element. And lastly it provides typeclass instances for verifying when     *)
(* a (set_system T) is really a filter in T, as a Filter or Properfilter.     *)
(*                                                                            *)
(* ## Filter displays                                                         *)
(*                                                                            *)
(* Similar to orders in MathComp, "filter displays" of type `filter_display`  *)
(* are associated with every filtered type. These displays can then be used   *)
(* for pretty-printing purposes. In the case of topologies, this is useful    *)
(* when a single carrier type may be endowed with multiple distinct           *)
(* topologies that should be displayed differently.                           *)
(*                                                                            *)
(* Much like in MathComp, displays cannot help refine type inference on their *)
(* own: the display is inferred from an alias of the carried type, never the  *)
(* other way around.                                                          *)
(*                                                                            *)
(* New filter displays should be defined as opaque terms of type              *)
(* `filter_display` using the idiom :                                         *)
(* ``` Fact my_display : filter_display. Proof. by []. Qed. ```               *)
(* Any additional arguments needed for pretty-printing may be added to this   *)
(* declaration.                                                               *)
(*                                                                            *)
(* The type `filter_display` has a constructor `default_fdisp` that triggers  *)
(* default notations (like any display not associated with custom ones).      *)
(* It should preferably be used when a given filtered structure is considered *)
(* "natural", "default", or otherwise does not require custom                 *)
(* pretty-printing.                                                           *)
(*                                                                            *)
(* ## Structure of filter                                                     *)
(*                                                                            *)
(* `filter_display`                                                           *)
(* : type of filter displays                                                  *)
(*                                                                            *)
(* `filteredType d U`                                                         *)
(* : interface type for types whose elements represent sets of sets on `U`,   *)
(* : with display `d`                                                         *)
(* : These sets are intended to be filters on `U` but this is not enforced    *)
(* : yet.                                                                     *)
(* : The HB class is called `Filtered`.                                       *)
(* : It extends `Pointed`.                                                    *)
(*                                                                            *)
(* `nbhs p`                                                                   *)
(* : set of sets associated to p (in a filtered type)                         *)
(*                                                                            *)
(* `pfilteredType d U`                                                        *)
(* : a pointed and filtered type                                              *)
(*                                                                            *)
(* `hasNbhs d`                                                                *)
(* : factory for `filteredType`                                               *)
(*                                                                            *)
(* `nbhsType d`                                                               *)
(* : type of a structure that has a set system of neighborhoods associated to *)
(* : each point, with display `d`                                             *)
(*                                                                            *)
(* `pnbhsType d`                                                              *)
(* : same as `nbhsType` for pointed types                                     *)
(*                                                                            *)
(* `continuous f`                                                             *)
(* : `f` is continuous w.r.t the topology                                     *)
(*                                                                            *)
(* `isSubNbhs d' d V S U`                                                     *)
(* : interface that states the continuity of `val` for `U` which has a        *)
(* : `subChoiceType` and a `nbhsType d'`, with V being a `nbhsType d`         *)
(*                                                                            *)
(* `subNbhsType d' V S`                                                       *)
(* : structure that extends a `subChoiceType`/`nbhsType` with the             *)
(* : `isSubNbhs` interface                                                    *)
(* : The HB class is SubNbhs.                                                 *)
(*                                                                            *)
(* `filterI_iter F n`                                                         *)
(* : `n`th stage of recursively building the filter of finite intersections   *)
(* : of `F`                                                                   *)
(*                                                                            *)
(* `open_finI_from D f`                                                       *)
(* : set of `\bigcap_(i in E) f i` where `E` is a a finite subset of `D`      *)
(*                                                                            *)
(* We endow several standard types with the structure of filter, e.g.:        *)
(* - products `(X1 * X2)%type` (display `prod_display`)                       *)
(* - matrices `'M[X]_(m, n)` (display `matrix_display`)                       *)
(* - natural numbers `nat`                                                    *)
(*                                                                            *)
(* ## Theory of filters                                                       *)
(* ```                                                                        *)
(*                  filter_from D B == set of the supersets of the elements   *)
(*                                     of the family of sets B whose indices  *)
(*                                     are in the domain D                    *)
(*                                     This is a filter if (B_i)_(i in D)     *)
(*                                     forms a filter base.                   *)
(*                  filter_prod F G == product of the filters F and G         *)
(*                        F `=>` G <-> G is included in F                     *)
(*                                     F and G are sets of sets.              *)
(*                              \oo == "eventually" filter on nat: set of     *)
(*                                     predicates on natural numbers that are *)
(*                                     eventually true                        *)
(*                         F --> G <-> the canonical filter associated to G   *)
(*                                     is included in the canonical filter    *)
(*                                     associated to F                        *)
(*                            lim F == limit of the canonical filter          *)
(*                                     associated with F if there is such a   *)
(*                                     limit, i.e., an element l such that    *)
(*                                     the canonical filter associated to l   *)
(*                                     is a subset of F                       *)
(*                     [lim F in T] == limit of the canonical filter          *)
(*                                     associated to F in T where T has type  *)
(*                                     filteredType U                         *)
(*                    [cvg F in T] <-> the canonical filter associated to F   *)
(*                                     converges in T                         *)
(*                           cvg F <-> same as [cvg F in T] where T is        *)
(*                                     inferred from the type of the          *)
(*                                     canonical filter associated to F       *)
(*                         Filter F == type class proving that the set of     *)
(*                                     sets F is a filter                     *)
(*                   ProperFilter F == type class proving that the set of     *)
(*                                     sets F is a proper filter              *)
(*                    UltraFilter F == type class proving that the set of     *)
(*                                     sets F is an ultrafilter               *)
(*                      filter_on T == interface type for sets of sets on T   *)
(*                                     that are filters                       *)
(*                  FilterType F FF == packs the set of sets F with the proof *)
(*                                     FF of Filter F to build a filter_on T  *)
(*                                     structure                              *)
(*                     pfilter_on T == interface type for sets of sets on T   *)
(*                                     that are proper filters                *)
(*                 PFilterPack F FF == packs the set of sets F with the proof *)
(*                                     FF of ProperFilter F to build a        *)
(*                                     pfilter_on T structure                 *)
(*                         fmap f F == image of the filter F by the function  *)
(*                                     f                                      *)
(*                     E @[x --> F] == image of the canonical filter          *)
(*                                     associated to F by the function        *)
(*                                     (fun x => E)                           *)
(*                            f @ F == image of the canonical filter          *)
(*                                     associated to F by the function f      *)
(*                        fmapi f F == image of the filter F by the relation  *)
(*                                     f                                      *)
(*                    E `@[x --> F] == image of the canonical filter          *)
(*                                     associated to F by the relation        *)
(*                                     (fun x => E)                           *)
(*                           f `@ F == image of the canonical filter          *)
(*                                     associated to F by the relation f      *)
(*                       globally A == filter of the sets containing A        *)
(*                @frechet_filter T := [set S : set T | finite_set (~` S)]    *)
(*                                     a.k.a. cofinite filter                 *)
(*                       within D F == restriction of the filter F to the     *)
(*                                     domain D                               *)
(*               principal_filter x == filter containing every superset of x  *)
(*            principal_filter_type == alias for choice types with principal  *)
(*                                     filters                                *)
(*                subset_filter F D == similar to within D F, but with        *)
(*                                     dependent types                        *)
(*           powerset_filter_from F == the filter of downward closed subsets  *)
(*                                     of F.                                  *)
(*                                     Enables use of near notation to pick   *)
(*                                     suitably small members of F            *)
(*                      in_filter F == interface type for the sets that       *)
(*                                     belong to the set of sets F            *)
(*                      InFilter FP == packs a set P with a proof of F P to   *)
(*                                     build a in_filter F structure          *)
(* ```                                                                        *)
(*                                                                            *)
(* ## Near notations and tactics                                              *)
(* The purpose of the near notations and tactics is to make the manipulation  *)
(* of filters easier. Instead of proving $F\; G$, one can prove $G\; x$ for   *)
(* $x$ "near F", i.e., for x such that H x for H arbitrarily precise as long  *)
(* as $F\; H$. The near tactics allow for a delayed introduction of $H$:      *)
(* $H$ is introduced as an existential variable and progressively             *)
(* instantiated during the proof process.                                     *)
(*                                                                            *)
(* ### Notations                                                              *)
(* ```                                                                        *)
(*                      {near F, P} == the property P holds near the          *)
(*                                     canonical filter associated to F       *)
(*                                     P must have the form forall x, Q x.    *)
(*                                     Equivalent to F Q.                     *)
(*                                     Prefer this notation when P is an      *)
(*                                     existing statement to be relativised   *)
(*                                     (i.e., has its own definition).        *)
(*          \forall x \near F, P x <-> F (fun x => P x).                      *)
(*                                     Prefer this notation when the          *)
(*                                     statement forall x, P x does not stand *)
(*                                     alone.                                 *)
(*                  {near F & G, P} == same as {near H, P}, where H is the    *)
(*                                     product of the filters F and G         *)
(*   \forall x \near F & y \near G, P x y := {near F & G, forall x y, P x y}  *)
(*     \forall x & y \near F, P x y == same as before, with G = F             *)
(*                     x \is_near F == x belongs to a set P : in_filter F     *)
(* ```                                                                        *)
(*                                                                            *)
(* ### Tactics                                                                *)
(* - `near=> x` introduces x.                                                 *)
(*   On the goal `\forall x \near F, G x`, introduces the variable `x` and an *)
(*   "existential", and an unaccessible hypothesis `?H x` and asks the user   *)
(*   to prove `(G x)` in this context.                                        *)
(*   Under the hood, it delays the proof of `F ?H` and waits for `near: x`.   *)
(*   Also exists under the form `near=> x y`.                                 *)
(* - `near: x` discharges x.                                                  *)
(*   On the goal `H_i x`, and where `x \is_near F`, it asks the user to prove *)
(*   that `\forall x \near F, H_i x`, provided that `H_i x` does not depend   *)
(*   on variables introduced after `x`.                                       *)
(*   Under the hood, it refines by intersection the existential variable `?H` *)
(*   attached to `x`, computes the intersection with `F`, and asks the user   *)
(*   to prove `F H_i`, right now.                                             *)
(* - `end_near` should be used to close remaining existentials trivially.     *)
(* - `near F => x` poses a variable near `F`, where `F` is a proper filter.   *)
(*   It adds to the context a variable `x` that `\is_near F`, i.e., one may   *)
(*   assume `H x` for any `H` in `F`. This new variable `x` can be dealt with *)
(*   using `near: x`, as for variables introduced by `near=>`.                *)
(* - `near do tac` does `near=> x; tac; near: x` where `x` is a fresh         *)
(*   variable                                                                 *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Making sure that [Program] does not automatically introduce *)
#[global,export] Obligation Tactic := idtac.

Import Order.TTheory GRing.Theory Num.Theory.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Reserved Notation "{ 'near' x , P }" (at level 0, format "{ 'near'  x ,  P }").
Reserved Notation "'\forall' x '\near' x_0 , P"
  (at level 200, x name, P at level 200,
   format "'\forall'  x  '\near'  x_0 ,  P").
Reserved Notation "{ 'near' x & y , P }"
  (at level 0, format "{ 'near'  x  &  y ,  P }").
Reserved Notation "'\forall' x '\near' x_0 & y '\near' y_0 , P"
  (at level 200, x name, y name, P at level 200,
   format "'\forall'  x  '\near'  x_0  &  y  '\near'  y_0 ,  P").
Reserved Notation "'\forall' x & y '\near' z , P"
  (at level 200, x name, y name, P at level 200,
   format "'\forall'  x  &  y  '\near'  z ,  P").
(*Reserved Notation "[ 'filter' 'of' x ]" (format "[ 'filter'  'of'  x ]").*)
Reserved Notation "F `=>` G" (at level 70, format "F  `=>`  G").
Reserved Notation "F --> G" (at level 70, format "F  -->  G").
Reserved Notation "[ 'lim' F 'in' T ]" (format "[ 'lim'  F  'in'  T ]").
Reserved Notation "[ 'cvg' F 'in' T ]" (format "[ 'cvg'  F  'in'  T ]").
Reserved Notation "x \is_near F" (at level 10, format "x  \is_near  F").
Reserved Notation "E @[ x --> F ]"
  (at level 60, x name, format "E  @[ x  -->  F ]").
Reserved Notation "E @[ x \oo ]"
  (at level 60, x name, format "E  @[ x  \oo ]").
Reserved Notation "f @ F" (at level 60, format "f  @  F").
Reserved Notation "E `@[ x --> F ]"
  (at level 60, x name, format "E  `@[ x  -->  F ]").
Reserved Notation "f `@ F" (at level 60, format "f  `@  F").

(** Filters *)

HB.mixin Record isFilter {T : Type} (F : set T -> Prop) : Prop := {
  filterT : F setT ;
  filterI : setI_closed F ;
  filterS : forall P Q : set T, P `<=` Q -> F P -> F Q
}.

#[short(type="filterType"),primitive]
HB.structure Definition Filter {T : Type} :=
  { F of isFilter T F }.
Arguments filterS {T F} [P Q] _ : rename.
Arguments filterI {T F} [A B] : rename.

HB.mixin Record Filter_isProper {T : Type} (F : set T -> Prop) := {
  filter_ex : forall A, F A -> A !=set0
}.

#[short(type="properFilterType"),primitive]
HB.structure Definition ProperFilter {T : Type} :=
  { F of Filter T F & Filter_isProper T F }.
Arguments filter_ex {T F} [A] _ : rename.

Definition filter_set_system {T} : filterType T -> set_system T
  := fun x => x.
Definition pfilter_set_system {T} : properFilterType T -> set_system T
  := fun x => x.
#[reversible]
Coercion filter_set_system : filterType >-> set_system.
#[reversible]
Coercion pfilter_set_system : properFilterType >-> set_system.

HB.factory Record isProperFilter {T : Type} (F : set_system T) : Prop := {
  filterT : F setT ;
  filterI : setI_closed F ;
  filterS : forall P Q : set T, P `<=` Q -> F P -> F Q ;
  filter_ex : forall A, F A -> A !=set0
}.
HB.builders Context T F & isProperFilter T F.

HB.instance Definition _ := isFilter.Build T F filterT filterI filterS.
HB.instance Definition _ := Filter_isProper.Build T F filter_ex.

HB.end.

Notation is_filter := (isFilter.axioms_ _).
Notation is_proper_filter := (isProperFilter.axioms_ _).

Lemma is_filterP {T} (F : filterType T) : is_filter F.
Proof. by split; [exact: filterT|exact: filterI|exact: filterS]. Qed.

Hint Extern 0 (is_filter _) => solve [apply: is_filterP] : core.

Lemma filter_is_proper_filter {T} (F : set_system T) :
  (forall A, F A -> A !=set0) ->
  is_filter F ->
  is_proper_filter F.
Proof. by move=> + []. Qed.

#[deprecated(since="analysis 1.21.0", use=filter_is_proper_filter)]
Notation Build_ProperFilter_ex := filter_is_proper_filter.

Lemma is_proper_filterP {T} (F : properFilterType T) : is_proper_filter F.
Proof. by apply: filter_is_proper_filter => //; exact: filter_ex. Qed.

Hint Extern 0 (is_proper_filter _) => solve [apply: is_proper_filterP] : core.

Inductive filter_spec {T} (F : set_system T) : set_system T -> Prop :=
| IsFilter (G : filterType T) : filter_spec F G.

Lemma filterP {T} (F : set_system T) : is_filter F -> filter_spec F F.
Proof.
move=> FP.
pose G := HB.pack_for (filterType T) (F : _ -> _) FP.
by have -> : F = G.
Qed.

Inductive proper_filter_spec {T} (F : set_system T) : set_system T -> Prop :=
| IsProperFilter (G : properFilterType T) : proper_filter_spec F G.

Lemma proper_filterP {T} (F : set_system T) :
  is_proper_filter F -> proper_filter_spec F F.
Proof.
move=> FP.
pose G := HB.pack_for (properFilterType T) (F : _ -> _) FP.
by have -> : F = G.
Qed.

Section filter_setT.
Context {T : Type}.

#[refine]
Let filter_setT := isFilter.Build T [set: set T] _ _ _.
Proof. all: by []. Qed.

HB.instance Definition _ := filter_setT.

End filter_setT.

Lemma filterP_strong T (F : filterType T) (P : set T) :
  (exists Q : set T, exists FQ  : F Q, forall x : T, Q x -> P x) <-> F P.
Proof.
split; last by exists P.
by move=> [Q [FQ QP]]; apply: (filterS QP).
Qed.

Lemma filter_not_empty_ex {T} {F : set_system T} :
  ~ F set0 -> forall A, F A -> A !=set0.
Proof. by apply: contra_notP => /existsPNP[A + /nonemptyPn <-]. Qed.

Lemma filter_not_empty {T} {F : properFilterType T} : ~ F set0.
Proof. by case/filter_ex. Qed.

Hint Extern 0 (~ (_ set0)) => solve [apply: filter_not_empty] : core.

Lemma filter_getP {T : pointedType} (F : properFilterType T) (P : set T) :
  F P -> P (get P).
Proof. by move=> /filter_ex /getPex. Qed.

(* Filtered types *)

Inductive filter_display := default_fdisp.

Declare Scope fdisp_scope.
Delimit Scope fdisp_scope with fd.
Bind Scope fdisp_scope with filter_display.

(**md `with_fdisp T` is an alias of `T` with an alternative display *)
Definition with_fdisp (d : filter_display) (T : Type) := T.

HB.mixin Record isPreFiltered (d : filter_display) U T := {
  nbhs : T -> set_system U
}.

#[short(type="preFilteredType")]
HB.structure Definition PreFiltered d (U : Type) :=
  { T of isPreFiltered d U T }.
Arguments nbhs {_ _ _} _ _ : simpl never.

HB.structure Definition ChoicePreFiltered d (U : Type) :=
  { T of PreFiltered d U T & Choice T }.

#[short(type="pPreFilteredType")]
HB.structure Definition PointedPreFiltered d (U : Type) :=
  { T of Pointed T & PreFiltered d U T }.

HB.mixin Record PreFiltered_isFiltered d U T & PreFiltered d U T := {
  nbhs_is_filter : forall x : T, is_filter (nbhs x)
}.

#[short(type="filteredType")]
HB.structure Definition Filtered d (U : Type) :=
  { T of PreFiltered d U T & PreFiltered_isFiltered d U T }.

HB.structure Definition ChoiceFiltered d (U : Type) :=
  { T of Filtered d U T & Choice T }.

#[short(type="pfilteredType")]
HB.structure Definition PointedFiltered d (U : Type) :=
  {T of Pointed T & Filtered d U T}.

HB.mixin Record Filtered_isProperFiltered d U T & Filtered d U T := {
  nbhs_filter_ex : forall (x : T) A, nbhs x A -> A !=set0
}.

#[short(type="properFilteredType")]
HB.structure Definition ProperFiltered d (U : Type) :=
  { T of Filtered d U T & Filtered_isProperFiltered d U T }.

HB.structure Definition ChoiceProperFiltered d (U : Type) :=
  { T of ProperFiltered d U T & Choice T }.

#[short(type="pProperFilteredType")]
HB.structure Definition PointedProperFiltered d (U : Type) :=
  {T of Pointed T & ProperFiltered d U T}.

HB.instance Definition _ {d U} {T : filteredType d U} (x : T) :=
  nbhs_is_filter x.

HB.instance Definition _ {d U} {T : properFilteredType d U} (x : T) :=
  Filter_isProper.Build _ (nbhs x) (nbhs_filter_ex x).

HB.factory Record PreFiltered_isProperFiltered
    (d : filter_display) U T & PreFiltered d U T := {
  nbhs_pfilter : forall x : T, is_proper_filter (nbhs x)
}.
HB.builders Context d U T & PreFiltered_isProperFiltered d U T.

Let nbhs_filter (x : T) : is_filter (nbhs x).
Proof. by case: (nbhs_pfilter x). Qed.

Let nbhs_filter_ex (x : T) := isProperFilter.filter_ex (nbhs_pfilter x).

HB.instance Definition _ := PreFiltered_isFiltered.Build d U T nbhs_filter.
HB.instance Definition _ :=
  Filtered_isProperFiltered.Build d U T nbhs_filter_ex.

HB.end.

HB.factory Record isFiltered (d : filter_display) U T := {
  nbhs : T -> filterType U
}.
HB.builders Context d U T & isFiltered d U T.

HB.instance Definition _ := isPreFiltered.Build d U T nbhs.

HB.instance Definition _ :=
  PreFiltered_isFiltered.Build d U T (fun x => is_filterP (nbhs x)).

HB.end.

HB.factory Record isProperFiltered (d : filter_display) U T := {
  nbhs : T -> properFilterType U
}.
HB.builders Context d U T & isProperFiltered d U T.

HB.instance Definition _ := isFiltered.Build d U T nbhs.

HB.instance Definition _ :=
  Filtered_isProperFiltered.Build d U T (fun x => @filter_ex _ (nbhs x)).

HB.end.

HB.instance Definition _ d (T : choiceType) := Choice.on (with_fdisp d T).
HB.instance Definition _ d (T : pointedType) := Pointed.on (with_fdisp d T).
HB.instance Definition _ d T (S : pred T) (U : subChoiceType S)
  := SubChoice.on (with_fdisp d U).
HB.instance Definition _ d' U d (T : preFilteredType d U) :=
  isPreFiltered.Build d' U (with_fdisp d' T) nbhs.
HB.instance Definition _ d' U d (T : filteredType d U) :=
  isFiltered.Build d' U (with_fdisp d' T) nbhs.
HB.instance Definition _ d' U d (T : properFilteredType d U) :=
  isProperFiltered.Build d' U (with_fdisp d' T) nbhs.

HB.instance Definition _ T := Equality.on (set_system T).
HB.instance Definition _ T := Choice.on (set_system T).
HB.instance Definition _ T := Pointed.on (set_system T).
HB.instance Definition _ T :=
  isPreFiltered.Build default_fdisp T (set_system T) id.
HB.instance Definition _ T :=
  isFiltered.Build default_fdisp T (filterType T) (fun x => x :> set_system T).
HB.instance Definition _ T :=
  isProperFiltered.Build default_fdisp T (properFilterType T)
    (fun x => x :> set_system T).

HB.mixin Record selfFiltered T := {}.

#[short(type="preNbhsType")]
HB.structure Definition PreNbhs d :=
  { T of ChoicePreFiltered d T T & selfFiltered T }.

#[short(type="pPreNbhsType")]
HB.structure Definition PointedPreNbhs d :=
  { T of Pointed T & PreNbhs d T }.

#[short(type="nbhsType")]
HB.structure Definition Nbhs d :=
  { T of ChoiceFiltered d T T & selfFiltered T }.

#[short(type="pnbhsType")]
HB.structure Definition PointedNbhs d :=
  { T of Pointed T & Nbhs d T }.

#[short(type="properNbhsType")]
HB.structure Definition ProperNbhs d :=
  { T of ChoiceProperFiltered d T T & selfFiltered T }.

#[short(type="pProperNbhsType")]
HB.structure Definition PointedProperNbhs d :=
  { T of Pointed T & ProperNbhs d T }.

HB.factory Record hasPreNbhs (d : filter_display) T & Choice T :=
  { nbhs : T -> set_system T }.
HB.builders Context d T & hasPreNbhs d T.
  HB.instance Definition _ := isPreFiltered.Build d T T nbhs.
  HB.instance Definition _ := selfFiltered.Build T.
HB.end.

HB.factory Record hasNbhs (d : filter_display) T & Choice T :=
  { nbhs : T -> filterType T }.
HB.builders Context d T & hasNbhs d T.
  HB.instance Definition _ := isFiltered.Build d T T nbhs.
  HB.instance Definition _ := selfFiltered.Build T.
HB.end.

HB.factory Record hasProperNbhs (d : filter_display) T & Choice T :=
  { nbhs : T -> properFilterType T }.
HB.builders Context d T & hasProperNbhs d T.
  HB.instance Definition _ := isProperFiltered.Build d T T nbhs.
  HB.instance Definition _ := selfFiltered.Build T.
HB.end.

HB.instance Definition _ d' d (T : nbhsType d) :=
  hasNbhs.Build d' (with_fdisp d' T) (@nbhs _ _ T).
HB.instance Definition _ d' d (T : properNbhsType d) :=
  hasProperNbhs.Build d' (with_fdisp d' T) (@nbhs _ _ T).
HB.instance Definition _ d' d U (T : pfilteredType d U) :=
  PointedFiltered.on (with_fdisp d' T).
HB.instance Definition _ d' d (T : pnbhsType d) :=
  PointedNbhs.on (with_fdisp d' T).

Definition filter_from {I T : Type} (D : set I) (B : I -> set T) :
  set_system T := [set P | exists2 i, D i & B i `<=` P].

(* the canonical filter on matrices on X is the product of the canonical filter
   on X *)
HB.instance Definition _ m n X d (Z : preFilteredType d X) :=
  isPreFiltered.Build default_fdisp
  'M[X]_(m, n) 'M[Z]_(m, n) (fun mx => filter_from
    [set P | forall i j, nbhs (mx i j) (P i j)]
    (fun P => [set my : 'M[X]_(m, n) | forall i j, P i j (my i j)])).

HB.instance Definition _ m n d (X : preNbhsType d) :=
  selfFiltered.Build 'M[X]_(m, n).

Definition filter_prod {T U : Type}
  (F : set_system T) (G : set_system U) : set_system (T * U) :=
  filter_from (fun P => F P.1 /\ G P.2) (fun P => P.1 `*` P.2).

Section Near.

Local Notation "{ 'all1' P }" := (forall x, P x : Prop) (at level 0).
Local Notation "{ 'all2' P }" := (forall x y, P x y : Prop) (at level 0).
Local Notation "{ 'all3' P }" := (forall x y z, P x y z: Prop) (at level 0).
Local Notation ph := (phantom _).

Definition prop_near1 {X d} {fX : preFilteredType d X} (x : fX)
   P (phP : ph {all1 P}) := nbhs x P.

Definition prop_near2 {X X' d} {fX : preFilteredType d X} {d'}
  {fX' : preFilteredType d' X'} (x : fX) (x' : fX') := fun P & ph {all2 P} =>
  filter_prod (nbhs x) (nbhs x') (fun x => P x.1 x.2).
End Near.

Notation "{ 'near' x , P }" :=
  (@prop_near1 _ _ _ x _ (inPhantom P)) : type_scope.
Notation "'\forall' x '\near' x_0 , P" := {near x_0, forall x, P} : type_scope.
Notation "{ 'near' x & y , P }" :=
  (@prop_near2 _ _ _ _ _ _ x y _ (inPhantom P)) : type_scope.
Notation "'\forall' x '\near' x_0 & y '\near' y_0 , P" :=
  {near x_0 & y_0, forall x y, P} : type_scope.
Notation "'\forall' x & y '\near' z , P" :=
  {near z & z, forall x y, P} : type_scope.
Arguments prop_near1 : simpl never.
Arguments prop_near2 : simpl never.

Lemma nearE {T} {F : set_system T} (P : set T) :
  (\forall x \near F, P x) = F P.
Proof. by []. Qed.

Lemma eq_near {T} {F : set_system T} (P Q : set T) :
  (forall x, P x <-> Q x) ->
  (\forall x \near F, P x) = (\forall x \near F, Q x).
Proof. by move=> /predeqP ->. Qed.

Lemma nbhs_filterE {T : Type} (F : set_system T) : nbhs F = F.
Proof. by []. Qed.

Module Export NbhsFilter.
Definition nbhs_simpl := (@nbhs_filterE).
End NbhsFilter.

Definition cvg_to {T : Type} (F G : set_system T) := G `<=` F.
Notation "F `=>` G" := (cvg_to F G) : classical_set_scope.

Lemma cvg_refl T (F : set_system T) : F `=>` F. Proof. exact. Qed.
Arguments cvg_refl {T F}.
#[global] Hint Resolve cvg_refl : core.

Lemma cvg_trans T (G F H : set_system T) :
  (F `=>` G) -> (G `=>` H) -> (F `=>` H).
Proof. by move=> FG GH P /GH /FG. Qed.

Notation "F --> G" := (cvg_to (nbhs F) (nbhs G)) : classical_set_scope.
Definition type_of_filter {T} (F : set_system T) := T.

Definition lim_in {U : Type} {d} (T : pPreFilteredType d U) :=
  fun F : set_system U => get (fun l : T => F --> l).
Notation "[ 'lim' F 'in' T ]" := (@lim_in _ _ T (nbhs F)) : classical_set_scope.
Definition lim {d} {T : pPreNbhsType d} (F : set_system T) := [lim F in T].
Notation "[ 'cvg' F 'in' T ]" := (F --> [lim F in T]) : classical_set_scope.
Notation cvg F := (F --> lim F).

(* :TODO: ultimately nat could be replaced by any lattice *)
Definition eventually := filter_from setT (fun N => [set n | (N <= n)%N]).
Notation "'\oo'" := eventually : classical_set_scope.

Section PreFilteredTheory.

HB.instance Definition _ X1 X2 d1 (Z1 : preFilteredType d1 X1) d2
  (Z2 : preFilteredType d2 X2) :=
  isPreFiltered.Build default_fdisp (X1 * X2)%type (Z1 * Z2)%type
    (fun x => filter_prod (nbhs x.1) (nbhs x.2)).

HB.instance Definition _ d1 (X1 : preNbhsType d1) d2 (X2 : preNbhsType d2) :=
  selfFiltered.Build (X1 * X2)%type.

Lemma cvg_prod T
  {d1} {U : preFilteredType d1 T} {d1'} {U' : preFilteredType d1' T}
  {d2} {V : preFilteredType d2 T} {d2'} {V' : preFilteredType d2' T}
  (x : U) (l : U') (y : V) (k : V') :
  x --> l -> y --> k -> (x, y) --> (l, k).
Proof.
move=> xl yk X [[X1 X2] /= [HX1 HX2] H]; exists (X1, X2) => //=.
split; [exact: xl | exact: yk].
Qed.

Lemma cvg_in_ex {U d} (T : pPreFilteredType d U) (F : set_system U) :
  [cvg F in T] <-> (exists l : T, F --> l).
Proof. by split=> [cvg|/getPex//]; exists [lim F in T]. Qed.

Lemma cvg_ex {d} (T : pPreNbhsType d) (F : set_system T) :
  cvg F <-> (exists l : T, F --> l).
Proof. exact: cvg_in_ex. Qed.

Lemma cvg_inP {U d} (T : pPreFilteredType d U) (F : set_system U)
  (l : T) : F --> l -> [cvg F in T].
Proof. by move=> Fl; apply/cvg_in_ex; exists l. Qed.

Lemma cvgP {d} (T : pPreNbhsType d) (F : set_system T) (l : T) :
  F --> l -> cvg F.
Proof. exact: cvg_inP. Qed.

Lemma cvg_in_toP {U d} (T : pPreFilteredType d U) (F : set_system U) (l : T) :
  [cvg F in T] -> [lim F in T] = l -> F --> l.
Proof. by move=> /[swap]->. Qed.

Lemma cvg_toP {d} (T : pPreNbhsType d) (F : set_system T) (l : T) :
  cvg F -> lim F = l -> F --> l.
Proof. exact: cvg_in_toP. Qed.

Lemma dvg_inP {U d} (T : pPreFilteredType d U) (F : set_system U) :
  ~ [cvg F in T] -> [lim F in T] = point.
Proof. by rewrite /lim_in /=; case xgetP. Qed.

Lemma dvgP {d} (T : pPreNbhsType d) (F : set_system T) :
  ~ cvg F -> lim F = point.
Proof. exact: dvg_inP. Qed.

Lemma cvg_inNpoint {U d} (T : pPreFilteredType d U) (F : set_system U) :
  [lim F in T] != point -> [cvg F in T].
Proof. by apply: contra_neqP; apply: dvg_inP. Qed.

Lemma cvgNpoint {d} (T : pPreNbhsType d) (F : set_system T) :
  lim F != point -> cvg F.
Proof. exact: cvg_inNpoint. Qed.

End PreFilteredTheory.
Arguments cvg_inP {U d T F} l.
Arguments dvg_inP {U d} T {F}.
Arguments cvgP {d T F} l.
Arguments dvgP {d T F}.

Lemma nbhs_nearE {U d} {T : preFilteredType d U} (x : T) (P : set U) :
  nbhs x P = \forall x0 \near x, P x0.
Proof. by []. Qed.

Lemma near_nbhs {U d} {T : preFilteredType d U} (x : T) (P : set U) :
  (\forall x0 \near nbhs x, P x0) = (\forall x0 \near x, P x0).
Proof. by []. Qed.

Lemma near2_curry {U V} (F : set_system U) (G : set_system V) (P : U -> set V) :
  {near F & G, forall x y, P x y} = {near (F, G), forall x, P x.1 x.2}.
Proof. by []. Qed.

Lemma near2_pair {U V} (F : set_system U) (G : set_system V) (P : set (U * V)) :
  {near F & G, forall x y, P (x, y)} = {near (F, G), forall x, P x}.
Proof. by symmetry; congr (nbhs _); rewrite predeqE => -[]. Qed.

Definition near2E := (@near2_curry, @near2_pair).

Lemma filter_of_nearI d (X : Type) (fX : preFilteredType d X) (x : fX) P :
  nbhs x P = @prop_near1 X _ fX x P (inPhantom (forall x, P x)).
Proof. by []. Qed.

Lemma near_filter {T} (F : filterType T) (P : set T) :
  (\forall x \near F, P x) = (\forall x \near (F :> set_system T), P x).
Proof. by []. Qed.

Lemma filter_nbhsT {T : Type} (F : filterType T) : nbhs F setT.
Proof. exact: filterT. Qed.

Lemma nearT {T : Type} (F : filterType T) : \forall _ \near F, True.
Proof. exact: filterT. Qed.

#[global] Hint Resolve filter_nbhsT : core.
#[global] Hint Resolve nearT : core.

Module Export NearNbhs.
Definition near_simpl := (@near_nbhs, filter_of_nearI, @near_filter).
End NearNbhs.

Lemma near_swap {U V} (F : set_system U) (G : set_system V) (P : U -> set V) :
  (\forall x \near F & y \near G, P x y) =
  (\forall y \near G & x \near F, P x y).
Proof.
rewrite propeqE; split => -[[/=A B] [FA FB] ABP];
by exists (B, A) => // -[x y] [/=Bx Ay]; apply: (ABP (y, x)).
Qed.

(* Near Tactic *)

Record in_filter T (F : set_system T) := InFilter {
  prop_in_filter_proj : T -> Prop;
  prop_in_filterP_proj : F prop_in_filter_proj
}.
(* add ball x e as a canonical instance of nbhs x *)

Module Type PropInFilterSig.
Axiom t : forall (T : Type) (F : set_system T), in_filter F -> T -> Prop.
Axiom tE : t = prop_in_filter_proj.
End PropInFilterSig.
Module PropInFilter : PropInFilterSig.
Definition t := prop_in_filter_proj.
Lemma tE : t = prop_in_filter_proj. Proof. by []. Qed.
End PropInFilter.
(* Coercion PropInFilter.t : in_filter >-> Funclass. *)
Notation prop_of := PropInFilter.t.
Definition prop_ofE := PropInFilter.tE.
Notation "x \is_near F" := (@PropInFilter.t _ F _ x).
Definition is_nearE := prop_ofE.

Lemma prop_ofP T F (iF : @in_filter T F) : F (prop_of iF).
Proof. by rewrite prop_ofE; apply: prop_in_filterP_proj. Qed.

Definition in_filterT T (F : filterType T) : @in_filter T F :=
  InFilter (filterT).
Canonical in_filterI T (F : filterType T) (P Q : @in_filter T F) :=
  InFilter (filterI (prop_in_filterP_proj P) (prop_in_filterP_proj Q)).

Lemma filter_near_of T (F : filterType T) (P : @in_filter T F) (Q : set T) :
  (forall x, prop_of P x -> Q x) -> F Q.
Proof.
by move: P => [P FP] /=; rewrite prop_ofE /= => /filterS; apply.
Qed.

Fact near_key : unit. Proof. exact. Qed.

Lemma mark_near (P : Prop) : locked_with near_key P -> P.
Proof. by rewrite unlock. Qed.

Lemma near_acc T (F : filterType T) (P : @in_filter T F) (Q : set T)
   (FQ : \forall x \near F, Q x) :
   locked_with near_key (forall x, prop_of (in_filterI P (InFilter FQ)) x -> Q x).
Proof. by rewrite unlock => x /=; rewrite !prop_ofE /= => -[Px]. Qed.

Lemma near_skip_subproof T (F : filterType T) (P Q : @in_filter T F)
    (G : set T) :
  locked_with near_key (forall x, prop_of P x -> G x) ->
  locked_with near_key (forall x, prop_of (in_filterI P Q) x -> G x).
Proof.
rewrite !unlock => FG x /=; rewrite !prop_ofE /= => -[Px Qx].
by have /= := FG x; apply; rewrite prop_ofE.
Qed.

Tactic Notation "near=>" ident(x) := apply: filter_near_of => x ?.

Ltac just_discharge_near x :=
  tryif match goal with Hx : x \is_near _ |- _ => move: (x) (Hx); apply: mark_near end
        then idtac else fail "the variable" x "is not a ""near"" variable".
Ltac near_skip :=
  match goal with |- locked_with near_key (forall _, @PropInFilter.t _ _ ?P _ -> _) =>
    tryif is_evar P then fail "nothing to skip" else apply: near_skip_subproof end.

Tactic Notation "near:" ident(x) :=
  just_discharge_near x;
  tryif do ![apply: near_acc; first shelve|near_skip]
  then idtac
  else fail "the goal depends on variables introduced after" x.

Ltac under_near i tac := near=> i; tac; near: i.
Tactic Notation "near=>" ident(i) "do" tactic3(tac) := under_near i ltac:(tac).
Tactic Notation "near=>" ident(i) "do" "[" tactic4(tac) "]" := near=> i do tac.
Tactic Notation "near" "do" tactic3(tac) :=
  let i := fresh "i" in under_near i ltac:(tac).
Tactic Notation "near" "do" "[" tactic4(tac) "]" := near do tac.

Ltac end_near := do ?exact: in_filterT.

Ltac done :=
  trivial; hnf; intros; solve
   [ do ![solve [trivial | apply: sym_equal; trivial]
         | discriminate | contradiction | split]
   | match goal with H : ~ _ |- _ => solve [case H; trivial] end
   | match goal with |- ?x \is_near _ => near: x; apply: prop_ofP end ].

Lemma have_near d U (fT : properFilteredType d U) (x : fT) (P : Prop) :
  (\forall x \near x, P) -> P.
Proof. by case/filter_ex. Qed.
Arguments have_near {d U fT} x.

Tactic Notation "near" constr(F) "=>" ident(x) :=
  apply: (have_near F); near=> x.

Lemma near T (F : set_system T) P (FP : F P) (x : T)
  (Px : prop_of (InFilter FP) x) : P x.
Proof. by move: Px; rewrite prop_ofE. Qed.
Arguments near {T F P} FP x Px.

Lemma nearW {T : Type} {F : filterType T} (P : T -> Prop) :
  (forall x, P x) -> (\forall x \near F, P x).
Proof. by move=> FP; apply: filterS filterT. Qed.

Lemma filterE {T : Type} {F : filterType T} (P : set T) :
  (forall x, P x) -> F P.
Proof. by move=> fP; apply: filterS filterT. Qed.

Lemma filter_app (T : Type) (F : filterType T) (P Q : set T) :
  F (fun x => P x -> Q x) -> F P -> F Q.
Proof. by move=> subPQ FP; near=> x do suff: P x.
Unshelve. all: by end_near. Qed.

Lemma filter_app2 (T : Type) (F : filterType T) (P Q R : set T) :
  F (fun x => P x -> Q x -> R x) ->
  F P -> F Q -> F R.
Proof. by move=> PQR FP; apply: filter_app; apply: filter_app FP. Qed.

Lemma filter_app3 (T : Type) (F : filterType T) (P Q R S : set T) :
  F (fun x => P x -> Q x -> R x -> S x) ->
  F P -> F Q -> F R -> F S.
Proof. by move=> PQR FP; apply: filter_app2; apply: filter_app FP. Qed.

Lemma filterS2 (T : Type) (F : filterType T) (P Q R : set T) :
  (forall x, P x -> Q x -> R x) ->
  F P -> F Q -> F R.
Proof. by move=> ?; apply: filter_app2; apply: filterE. Qed.

Lemma filterS3 (T : Type) (F : filterType T) (P Q R S : set T) :
  (forall x, P x -> Q x -> R x -> S x) ->
  F P -> F Q -> F R -> F S.
Proof. by move=> ?; apply: filter_app3; apply: filterE. Qed.

Lemma filter_const {T : Type} {F : properFilterType T} (P : Prop) :
  F (fun=> P) -> P.
Proof. by move=> FP; case: (filter_ex FP). Qed.

Lemma in_filter_from {I T : Type} (D : set I) (B : I -> set T) (i : I) :
  D i -> filter_from D B (B i).
Proof. by exists i. Qed.

Lemma in_nearW {T : Type} (F : filterType T) (P S : set T) :
  F S -> {in S, forall x, P x} -> \forall x \near F, P x.
Proof.
by move=> FS SP; apply: (@filterS _ F S) => // x /mem_set /SP.
Qed.

Lemma near_andP {T : Type} (F : filterType T) (b1 b2 : T -> Prop) :
  (\forall x \near F, b1 x /\ b2 x) <->
    (\forall x \near F, b1 x) /\ (\forall x \near F, b2 x).
Proof.
split=> [H|[H1 H2]]; first by split; apply: filterS H => ? [].
by apply: filterS2 H1 H2.
Qed.

Lemma nearP_dep {T U} {F : filterType T} {G : filterType U}
    (P : T -> U -> Prop) :
  (\forall x \near F & y \near G, P x y) ->
  \forall x \near F, \forall y \near G, P x y.
Proof.
move=> [[Q R] [/=FQ GR]] QRP.
by apply: filterS FQ => x Q1x; apply: filterS GR => y Q2y; apply: (QRP (_, _)).
Qed.

Lemma filter2P T U (F : filterType T) (G : filterType U)
    (P : set (T * U)) :
  (exists2 Q : set T * set U, F Q.1 /\ G Q.2
     & forall (x : T) (y : U), Q.1 x -> Q.2 y -> P (x, y))
   <-> \forall x \near (F, G), P x.
Proof.
split=> [][[A B] /=[FA GB] ABP]; exists (A, B) => //=.
  by move=> [a b] [/=Aa Bb]; apply: ABP.
by move=> a b Aa Bb; apply: (ABP (_, _)).
Qed.

Lemma filter_ex2 {T U : Type} (F : properFilterType T) (G : properFilterType U)
    (P : set T) (Q : set U) :
  F P -> G Q -> exists x : T, exists2 y : U, P x & Q y.
Proof. by move=> /filter_ex[x Px] /filter_ex[y Qy]; exists x, y. Qed.
Arguments filter_ex2 {T U F G _ _}.

Lemma filter_fromP {I T : Type} (D : set I) (B : I -> set T)
    (F : filterType T) :
  F `=>` filter_from D B <-> forall i, D i -> F (B i).
Proof.
split; first by move=> FB i ?; apply/FB/in_filter_from.
by move=> FB P [i Di BjP]; apply: (filterS BjP); apply: FB.
Qed.

Lemma filter_fromTP {I T : Type} (B : I -> set T) (F : filterType T) :
  F `=>` filter_from setT B <-> forall i, F (B i).
Proof. by rewrite filter_fromP; split=> [P i|P i _]; apply: P. Qed.

Lemma filter_from_filter {I T : Type} (D : set I) (B : I -> set T) :
  (exists i : I, D i) ->
  (forall i j, D i -> D j -> exists2 k, D k & B k `<=` B i `&` B j) ->
  is_filter (filter_from D B).
Proof.
move=> [i0 Di0] Binter; constructor; first by exists i0.
  move=> P Q [i Di BiP] [j Dj BjQ]; have [k Dk BkPQ]:= Binter _ _ Di Dj.
  by exists k => // x /BkPQ [/BiP ? /BjQ].
by move=> P Q subPQ [i Di BiP]; exists i => //; apply: subset_trans subPQ.
Qed.

Lemma filter_fromT_filter {I T : Type} (B : I -> set T) :
  (exists _ : I, True) ->
  (forall i j, exists k, B k `<=` B i `&` B j) ->
  is_filter (filter_from setT B).
Proof.
move=> exI BI; apply: filter_from_filter => //.
by move=> i j _ _; have [k] := BI i j; exists k.
Qed.

Lemma filter_from_proper {I T : Type} (D : set I) (B : I -> set T) :
  is_filter (filter_from D B) ->
  (forall i, D i -> B i !=set0) ->
  is_proper_filter (filter_from D B).
Proof.
move=> FF BN0; apply: filter_is_proper_filter => // P [i Di BiP].
by have [x Bix] := BN0 _ Di; exists x; apply: BiP.
Qed.

Section EventuallyFilter.

Let eventually_filter : is_proper_filter eventually.
Proof.
apply: filter_from_proper; last by move=> i _; exists i => /=.
apply: filter_fromT_filter; first by exists 0%N.
move=> i j; exists (maxn i j) => n //=.
by rewrite geq_max => /andP[ltin ltjn].
Qed.

HB.instance Definition _ := eventually_filter.

End EventuallyFilter.

Lemma filter_bigI T (I : choiceType) (D : {fset I}) (f : I -> set T)
    (F : filterType T) :
  (forall i, i \in D -> F (f i)) ->
  F (\bigcap_(i in [set` D]) f i).
Proof.
move=> FfD.
suff: F [set p | forall i, i \in enum_fset D -> f i p] by [].
have {FfD} : forall i, i \in enum_fset D -> F (f i) by move=> ? /FfD.
elim: (enum_fset D) => [|i s ihs] FfD; first exact: filterS filterT.
apply: (@filterS _ _ (f i `&` [set p | forall i, i \in s -> f i p])).
  by move=> p [fip fsp] j; rewrite inE => /orP [/eqP->|] //; apply: fsp.
apply: filterI; first by apply: FfD; rewrite inE eq_refl.
by apply: ihs => j sj; apply: FfD; rewrite inE sj orbC.
Qed.

Lemma filter_forall T (I : finType) (f : I -> set T) (F : filterType T) :
  (forall i : I, \forall x \near F, f i x) ->
  \forall x \near F, forall i, f i x.
Proof.
move=> fIF; apply: filterS (@filter_bigI T I [fset x in I]%fset f F _).
  by move=> x fIx i; have := fIx i; rewrite /= inE/=; apply.
by move=> i; rewrite inE/= => _; apply: (fIF i).
Qed.

Lemma filter_imply [T : Type] [P : Prop] [f : set T] [F : filterType T] :
  (P -> \forall x \near F, f x) -> \forall x \near F, P -> f x.
Proof.
move=> PF; near do move=> /asboolP.
by case: asboolP=> [/PF|_]; by [apply: filterS|apply: nearW].
Unshelve. all: by end_near. Qed.

(** Limits expressed with filters *)

Definition fmap {T U : Type} (f : T -> U) (F : set_system T) : set_system U :=
  [set P | F (f @^-1` P)].
Arguments fmap _ _ _ _ _ /.

Lemma fmapE {U V : Type} (f : U -> V)
  (F : set_system U) (P : set V) : fmap f F P = F (f @^-1` P).
Proof. by []. Qed.

Notation "E @[ x --> F ]" :=
  (fmap (fun x => E) (nbhs F)) : classical_set_scope.
Notation "E @[ x \oo ]" :=
  (fmap (fun x => E) \oo) : classical_set_scope.
Notation "f @ F" := (fmap f (nbhs F)) : classical_set_scope.

Notation limn F := (lim (F @ \oo)).
Notation cvgn F := (cvg (F @ \oo)).

Section FmapFilter.
Context {T U} (f : T -> U) (F : filterType T).

Let fmap_filter : is_filter (f @ F).
Proof.
constructor=> [|P Q|P Q PQ]; rewrite ?fmapE //=.
- exact: filterI.
- by apply: filterS => ? /PQ.
Qed.

HB.instance Definition _ := fmap_filter.

End FmapFilter.

Section FmapPFilter.
Context {T U} (f : T -> U) (F : properFilterType T).

Let fmap_pfilter : is_proper_filter (f @ F).
Proof.
apply: filter_is_proper_filter => //.
by move=> A /filter_ex[x ?]; exists (f x).
Qed.

HB.instance Definition _ := fmap_pfilter.

End FmapPFilter.

Definition fmapi {T U : Type} (f : T -> set U) (F : set_system T) :
    set_system _ :=
  [set P | \forall x \near F, exists y, f x y /\ P y].

Notation "E `@[ x --> F ]" :=
  (fmapi (fun x => E) (nbhs F)) : classical_set_scope.
Notation "f `@ F" := (fmapi f (nbhs F)) : classical_set_scope.

Lemma fmapiE {U V : Type} (f : U -> set V)
  (F : set_system U) (P : set V) :
  fmapi f F P = \forall x \near F, exists y, f x y /\ P y.
Proof. by []. Qed.

Lemma fmapi_filter T U (f : T -> set U) (F : filterType T) :
  {near F, is_totalfun f} -> is_filter (f `@ F).
Proof.
move=> f_totalfun; rewrite /fmapi; constructor.
- by apply: filterS f_totalfun => x [[y Hy] H]; exists y.
- move=> /= P Q FP FQ; near=> x.
    have [//|y [fxy Py]] := near FP x.
    have [//|z [fxz Qz]] := near FQ x.
    have [//|_ fx_prop] := near f_totalfun x.
    by exists y; split => //; split => //; rewrite [y](fx_prop _ z).
- move=> /= P Q subPQ FP; near=> x.
  by have [//|y [fxy /subPQ Qy]] := near FP x; exists y.
Unshelve. all: by end_near. Qed.

Lemma fmapi_proper_filter
  T U (f : T -> U -> Prop) (F : properFilterType T) :
  {near F, is_totalfun f} ->
  is_proper_filter (f `@ F).
Proof.
move=> f_totalfun; apply: filter_is_proper_filter; last exact: fmapi_filter.
by move=> P; rewrite /fmapi/= => /filter_ex [x [y [??]]]; exists y.
Qed.

Lemma cvg_id T (F : set_system T) : x @[x --> F] --> F.
Proof. exact. Qed.
Arguments cvg_id {T F}.

Lemma fmap_comp {A B C} (f : B -> C) (g : A -> B) (F : set_system A) :
  (f \o g)%FUN @ F = f @ (g @ F).
Proof. by []. Qed.

Lemma appfilter U V (f : U -> V) (F : set_system U) :
  f @ F = [set P : set _ | \forall x \near F, P (f x)].
Proof. by []. Qed.

Lemma cvg_app U V (F G : set_system U) (f : U -> V) :
  F --> G -> f @ F --> f @ G.
Proof. by move=> FG P /=; exact: FG. Qed.
Arguments cvg_app {U V F G} _.

Lemma cvgi_app U V (F G : set_system U) (f : U -> set V) :
  F --> G -> f `@ F --> f `@ G.
Proof. by move=> FG P /=; exact: FG. Qed.

Lemma cvg_comp T U V (f : T -> U) (g : U -> V)
  (F : set_system T) (G : set_system U) (H : set_system V) :
  f @ F `=>` G -> g @ G `=>` H -> g \o f @ F `=>` H.
Proof. by move=> fFG gGH; apply: cvg_trans gGH => P /fFG. Qed.
Arguments cvg_comp {T U V} f g {F G H}.

Lemma cvgi_comp T U V (f : T -> U) (g : U -> set V)
  (F : set_system T) (G : set_system U) (H : set_system V) :
  f @ F `=>` G -> g `@ G `=>` H -> g \o f `@ F `=>` H.
Proof. by move=> fFG gGH; apply: cvg_trans gGH => P /fFG. Qed.

Lemma near_eq_cvg {T U} {F : filterType T} (f g : T -> U) :
  {near F, f =1 g} -> g @ F `=>` f @ F.
Proof. by move=> eq_fg P /=; apply: filterS2 eq_fg => x /= <-. Qed.

Lemma near_eq_cvg_eq {T U} {F : filterType T} (f g : T -> U) :
  {near F, f =1 g} -> f @ F = g @ F.
Proof.
move=> fg; apply/seteqP; split; apply: near_eq_cvg => //.
by near do symmetry.
Unshelve. all: by end_near. Qed.

Lemma eq_cvg (T U : Type) (F : set_system T) (f g : T -> U) (x : set_system U) :
  f =1 g -> (f @ F --> x) = (g @ F --> x).
Proof. by move=> /funext->. Qed.

Lemma near_eq_is_cvg T d (U : pPreNbhsType d) (F : filterType T)
    (f g : T -> U) :
  {near F, f =1 g} -> cvg (f x @[x --> F]) -> cvg(g x @[x --> F]).
Proof. by move=> /near_eq_cvg_eq ->. Qed.

Lemma eq_is_cvg_in T d U (fT : pPreFilteredType d U) (F : set_system T)
    (f g : T -> U) :
  f =1 g -> [cvg (f @ F) in fT] = [cvg (g @ F) in fT].
Proof. by move=> /funext ->. Qed.

Lemma eq_is_cvg T d (U : pPreNbhsType d) (F : set_system T)
  (f g : T -> U) :
  f =1 g -> cvg (f @ F) = cvg (g @ F).
Proof. by move=> /funext->. Qed.

Lemma near_eq_lim T d (U : pPreNbhsType d)
    {F : filterType T} (f g : T -> U) :
  {near F, f =1 g} -> lim (f @ F) = lim (g @ F).
Proof. by move=> /near_eq_cvg_eq ->. Qed.

Lemma neari_eq_loc {T U} {F : filterType T} (f g : T -> set U) :
  {near F, f =2 g} -> g `@ F `=>` f `@ F.
Proof.
move=> eq_fg P /=; apply: filterS2 eq_fg => x eq_fg [y [fxy Py]].
by exists y; rewrite -eq_fg.
Qed.

Lemma cvg_near_const (T U : Type) (f : T -> U) (F : filterType T)
    (G : properFilterType U) :
  (\forall y \near G, \forall x \near F, f x = y) -> f @ F --> G.
Proof.
move=> fFG P /= GP; rewrite !near_simpl; apply: (have_near G).
by apply: filter_app fFG; near do apply: filterS => x /= ->.
Unshelve. all: by end_near. Qed.

Definition continuous_at d (T : preNbhsType d) d' (U : preNbhsType d')
  (x : T) (f : T -> U) := (f%function @ x --> f%function x).
Notation continuous f := (forall x, continuous_at x f).

Lemma continuous_comp d1 (R : preNbhsType d1) d2 (S : preNbhsType d2)
    d3 (T : preNbhsType d3) (f : R -> S) (g : S -> T) x :
  {for x, continuous f} -> {for (f x), continuous g} ->
  {for x, continuous (g \o f)}.
Proof. exact: cvg_comp. Qed.
Arguments continuous_comp {d1 R d2 S d3 T} f g {x}.

(*
HB.mixin Record isSubNbhs
    d' d (V : nbhsType d) (S : pred V) U & SubChoice V S U & Nbhs d' U :=
  { continuous_valE : continuous (val : U -> V) }.

#[short(type="subNbhsType")]
HB.structure Definition SubNbhs d' d (V : nbhsType d) (S : pred V) :=
  { U of SubChoice V S U & Nbhs d' U & isSubNbhs d' d V S U}. *)

Lemma near_fun d (T : preNbhsType d) d' (T' : preNbhsType d')
    (f : T -> T') (x : T) (P : T' -> Prop) :
  {for x, continuous f} ->
  (\forall y \near f x, P y) -> (\forall x0 \near x, P (f x0)).
Proof. exact. Qed.
Arguments near_fun {d T d' T'} f x.

(** Globally filter *)

Definition globally {T : Type} (A : set T) : set_system T :=
   [set P : set T | forall x, A x -> P x].
Arguments globally {T} A _ /.

Lemma globally0 {T : Type} (A : set T) : globally set0 A. Proof. by []. Qed.

Section GloballyFilter.
Context {T} (A : set T).

Let globally_filter : is_filter (globally A).
Proof.
constructor=> // P Q; last by move=> PQ AP x /AP /PQ.
by move=> AP AQ x Ax; split; [apply: AP|apply: AQ].
Qed.

HB.instance Definition _ := globally_filter.

End GloballyFilter.

Lemma globally_properfilter {T : Type} (A : set T) a :
  A a -> is_proper_filter (globally A).
Proof.
move=> Aa. 
by apply: filter_is_proper_filter => // B /(_ a Aa); exists a.
Qed.

(*
Global Instance globally_filter {T : Type} (A : set T) :
  Filter (globally A).
Proof.
constructor => //= P Q; last by move=> PQ AP x /AP /PQ.
by move=> AP AQ x Ax; split; [apply: AP|apply: AQ].
Qed.

Global Instance globally_properfilter {T : Type} (A : set T) a :
  A a -> ProperFilter (globally A).
Proof. by move=> Aa; apply: Build_ProperFilter => /(_ a); exact. Qed. *)

(** Specific filters *)

Section frechet_filter.
Context {T : Type}.

Definition frechet_filter := [set S : set T | finite_set (~` S)].

Lemma frechet_properfilter : infinite_set [set: T] ->
  is_proper_filter (frechet_filter).
Proof.
move=> infT; rewrite /frechet_filter.
constructor.
- by rewrite /= setCT.
- by move=> ? ?; rewrite /= setCI finite_setU.
- by move=> P Q PQ; apply/sub_finite_set/subsetC.
- by apply: filter_not_empty_ex; rewrite /= setC0.
Qed.

End frechet_filter.

HB.instance Definition _ := frechet_properfilter infinite_nat.

(** Filters for pairs *)

Section FilterProdFilter.
Context T U (F : filterType T) (G : filterType U).

Let filter_prod_filter : is_filter (filter_prod F G).
Proof.
apply: filter_from_filter.
  by exists (setT, setT); split; apply: filterT.
move=> [P Q] [P' Q'] /= [FP GQ] [FP' GQ'].
exists (P `&` P', Q `&` Q') => /=; first by split; apply: filterI.
by move=> [x y] [/= [??] []].
Qed.

HB.instance Definition _ := filter_prod_filter.

End FilterProdFilter.

Section FilterProdPFilter.
Context T U (F : properFilterType T) (G : properFilterType U).

Let filter_prod_pfilter : is_proper_filter (filter_prod F G).
Proof.
apply: filter_is_proper_filter => // P [[A B] /= []].
move=> /filter_ex[a Aa] /filter_ex[b Bb].
by move/(_ (a, b) (conj Aa Bb)); exists (a, b).
Qed.

HB.instance Definition _ := filter_prod_pfilter.

End FilterProdPFilter.

Lemma filter_prod1 {T U} {F : set_system T} {G : filterType U}
    (P : set T) :
  (\forall x \near F, P x) -> \forall x \near F & _ \near G, P x.
Proof. by move=> FP; exists (P, setT) => //= -[?? []]. Qed.

Lemma filter_prod2 {T U} {F : filterType T} {G : set_system U}
    (P : set U) :
  (\forall y \near G, P y) -> \forall _ \near F & y \near G, P y.
Proof. by move=> FP; exists (setT, P) => //= -[?? []]. Qed.

Program Definition in_filter_prod {T U} {F : set_system T} {G : set_system U}
  (P : in_filter F) (Q : in_filter G) : in_filter (filter_prod F G) :=
  @InFilter _ _ (fun x => prop_of P x.1 /\ prop_of Q x.2) _.
Next Obligation.
move=> T U F G P Q.
by exists (prop_of P, prop_of Q) => //=; split; exact: prop_ofP.
Qed.

Lemma near_pair {T U} {F : filterType T} {G : filterType U}
    (P : in_filter F) (Q : in_filter G) x :
  prop_of P x.1 -> prop_of Q x.2 -> prop_of (in_filter_prod P Q) x.
Proof. by case: x=> x y; do ?rewrite prop_ofE/=. Qed.

Lemma cvg_fst {T U F} {G : filterType U} : (@fst T U) @ filter_prod F G --> F.
Proof. by move=> P; exact: filter_prod1. Qed.

Lemma cvg_snd {T U} {F : filterType T} {G} : (@snd T U) @ filter_prod F G --> G.
Proof. by move=> P; exact: filter_prod2. Qed.

Lemma near_map {T U} (f : T -> U) (F : set_system T) (P : set U) :
  (\forall y \near f @ F, P y) = (\forall x \near F, P (f x)).
Proof. by []. Qed.

Lemma near_map2 {T T' U U'} (f : T -> U) (g : T' -> U')
      (F : filterType T) (G : filterType T') (P : U -> set U') :
  (\forall y \near f @ F & y' \near g @ G, P y y') =
  (\forall x \near F     & x' \near G     , P (f x) (g x')).
Proof.
rewrite propeqE; split=> -[[A B] /= [fFA fGB] ABP].
  exists (f @^-1` A, g @^-1` B) => //= -[x y /=] xyAB.
  by apply: (ABP (_, _)); apply: xyAB.
exists (f @` A, g @` B) => //=; last first.
  by move=> -_ [/= [x Ax <-] [x' Bx' <-]]; apply: (ABP (_, _)).
rewrite !nbhs_simpl /fmap /=; split.
  by apply: filterS fFA=> x Ax; exists x.
by apply: filterS fGB => x Bx; exists x.
Qed.

Lemma near_mapi {T U} (f : T -> set U) (F : set_system T) (P : set U) :
  (\forall y \near f `@ F, P y) = (\forall x \near F, exists y, f x y /\ P y).
Proof. by []. Qed.

Lemma filter_pair_set (T T' : Type) (F : filterType T) (F' : filterType T')
    (P : set T) (P' : set T') (Q : set (T * T')) :
  (forall x x', P x -> P' x' -> Q (x, x')) -> F P /\ F' P' ->
  filter_prod F F' Q.
Proof.
by move=> PQ [FP FP'];
   near=> x do [have := PQ x.1 x.2; rewrite -surjective_pairing; apply];
   [apply: cvg_fst | apply: cvg_snd].
Unshelve. all: by end_near. Qed.

Lemma filter_pair_near_of (T T' : Type) (F : filterType T) (F' : filterType T')
  (P : @in_filter T F) (P' : @in_filter T' F') (Q : set (T * T')) :
  (forall x x', prop_of P x -> prop_of P' x' -> Q (x, x')) ->
  filter_prod F F' Q.
Proof.
case: P P' => [P FP] [P' FP'] PQ; rewrite prop_ofE in FP FP' PQ.
by exists (P, P') => //= -[t t'] [] /=; exact: PQ.
Qed.

Tactic Notation "near=>" ident(x) ident(y) :=
  (apply: filter_pair_near_of => x y ? ?).
Tactic Notation "near" constr(F) "=>" ident(x) ident(y) :=
  apply: (have_near F); near=> x y.

Module Export NearMap.
Definition near_simpl := (@near_simpl, @near_map, @near_mapi, @near_map2).
Ltac near_simpl := rewrite ?near_simpl.
End NearMap.

Lemma filterN {R : numDomainType} (P : pred R) (F : set_system R) :
  (\forall x \near - x @[x --> F], (P \o -%R) x) = \forall x \near F, P x.
Proof. by rewrite near_simpl/= !nearE; under eq_fun do rewrite opprK. Qed.

Lemma cvg_pair {T U V} {F : filterType T} {G : filterType U} {H : filterType V}
    (f : T -> U) (g : T -> V) :
  f @ F --> G -> g @ F --> H ->
  (f x, g x) @[x --> F] --> (G, H).
Proof.
move=> fFG gFH P; rewrite !near_simpl => -[[A B] /=[GA HB] ABP]; near=> x.
by apply: (ABP (_, _)); split=> //=; near: x; [apply: fFG|apply: gFH].
Unshelve. all: by end_near. Qed.

Lemma cvg_comp2 {T U V W}
  {F : filterType T} {G : filterType U} {H : filterType V} {I : set_system W}
  (f : T -> U) (g : T -> V) (h : U -> V -> W) :
  f @ F --> G -> g @ F --> H ->
  h (fst x) (snd x) @[x --> (G, H)] --> I ->
  h (f x) (g x) @[x --> F] --> I.
Proof. by move=> fFG gFH hGHI P /= IP; apply: cvg_pair (hGHI _ IP). Qed.
Arguments cvg_comp2 {T U V W F G H I f g h} _ _ _.
Definition cvg_to_comp_2 := @cvg_comp2.

(* Lemma cvgi_comp_2 {T U V W} *)
(*   {F : set_system T} {G : set_system U} {H : set_system V} {I : set_system W} *)
(*   {FF : Filter F} *)
(*   (f : T -> U) (g : T -> V) (h : U -> V -> set W) : *)
(*   f @ F --> G -> g @ F --> H -> *)
(*   h (fst x) (snd x) `@[x --> (G, H)] --> I -> *)
(*   h (f x) (g x) `@[x --> F] --> I. *)
(* Proof. *)
(* intros Cf Cg Ch. *)
(* change (fun x => h (f x) (g x)) with (fun x => h (fst (f x, g x)) (snd (f x, g x))). *)
(* apply: cvgi_comp Ch. *)
(* now apply cvg_pair. *)
(* Qed. *)

(** Restriction of a filter to a domain *)

Section within.
Context {T : Type}.
Implicit Types (D : set T) (F : filterType T).

Definition within D (F : set_system T) : set_system T :=
  [set P | {near F, D `<=` P}].
Arguments within : simpl never.

Lemma near_withinE D (F : set_system T) (P : set T) :
  (\forall x \near within D F, P x) = {near F, D `<=` P}.
Proof. by []. Qed.

Lemma withinT F D : within D F D.
Proof. by rewrite /within/=; apply: filterE. Qed.

Lemma near_withinT F D : \forall x \near within D F, D x.
Proof. exact: withinT. Qed.

Lemma cvg_within {F} D : within D F --> F.
Proof. by move=> P; apply: filterS. Qed.

Lemma withinET {F} : within setT F = F.
Proof.
rewrite eqEsubset /within; split => X //=;
by apply: filter_app => //=; apply: nearW => // x; apply.
Qed.

End within.

Lemma cvg_to_withinP (T U : Type) {F : filterType T} {G : filterType U}
    (f : T -> U) (A : set U) :
  (f @ F --> within A G) <-> (f @ F --> G /\ \forall x \near F, A (f x)).
Proof.
split.
- move=> fFAG; split.
  + exact/(cvg_trans fFAG)/cvg_within.
  + by apply/fFAG; exact: withinT.
- move=> [+ fA] B => /[apply]; rewrite nbhs_simpl.
  by apply: filterS2 fA => t ?; exact.
Unshelve. all: by end_near. Qed.

Section WithinFilter.
Context T (D : set T) (F : filterType T).

Let within_filter : is_filter (@within T D F).
Proof.
rewrite /within; constructor => /=.
- exact: filterE.
- by move=> P Q/=; apply: filterS2 => x DP DQ Dx; split; [exact: DP|exact: DQ].
- by move=> P Q subPQ; apply: filterS => x DP /DP /subPQ.
Qed.

HB.instance Definition _ := within_filter.

End WithinFilter.

Lemma within_cvg_to_within {T U : Type} {F : filterType T} {G : filterType U}
    (f : T -> U) (A : set T) (B : set U) :
  (\forall x \near F, A x -> B (f x)) -> f @ F --> G ->
  f @ within A F --> within B G.
Proof.
move=> near_hom fFG; apply/cvg_to_withinP; split.
- by apply: cvg_trans fFG; apply: cvg_app; exact: cvg_within.
- by rewrite near_simpl near_withinE.
Qed.

Lemma filter_bigI_within T (I : choiceType) (D : {fset I}) (f : I -> set T)
    (F : filterType T) (P : set T) :
  (forall i, i \in D -> F [set j | P j -> f i j]) ->
  F ([set j | P j -> (\bigcap_(i in [set` D]) f i) j]).
Proof. exact: (@filter_bigI T I D f (within P _)). Qed.

Definition subset_filter {T} (F : set_system T) (D : set T) :=
  [set P : set {x | D x} | F [set x | forall Dx : D x, P (exist _ x Dx)]].
Arguments subset_filter {T} F D _.

Section SubsetFilter.
Context {T} (F : filterType T) (D : set T).

Let subset_filter_filter : is_filter (subset_filter F D).
Proof.
constructor; rewrite /subset_filter/=.
- exact: filterE.
- by move=> P Q/=; exact: filterS2.
- by move=> P Q subPQ; apply: filterS => R PD Dx; apply: subPQ.
Qed.

HB.instance Definition _ := subset_filter_filter.

End SubsetFilter.

Lemma subset_filter_proper {T} {F : filterType T} (D : set T) :
  (forall P, F P -> exists x, D x /\ P x) ->
  is_proper_filter (subset_filter F D).
Proof.
move=> DAP; apply: filter_is_proper_filter => //.
apply: filter_not_empty_ex; rewrite /subset_filter => subFD.
by have /(_ subFD) [? []] := DAP (~` D).
Qed.

(* For using near on sets in a filter *)
Section NearSet.
Context {Y : Type} (F : properFilterType Y).

Definition powerset_filter_from : set_system (set Y) := filter_from
  [set M | [/\ M `<=` F,
    (forall E1 E2, M E1 -> F E2 -> E2 `<=` E1 -> M E2) & M !=set0 ] ]
  id.

Section PowersetFilter.

Let powerset_filter_from_filter : is_proper_filter powerset_filter_from.
Proof.
apply: filter_is_proper_filter.
  by move=> A [B [_ _ /subset_nonempty /[apply]]].
apply: filter_from_filter.
  by exists F; split => //; exists setT; exact: filterT.
move=> M N /= [entM subM [M0 MM0]] [entN subN [N0 NN0]].
exists [set E | exists P Q, [/\ M P, N Q & E = P `&` Q] ]; first split.
- by move=> ? [? [? [? ? ->]]]; apply: filterI; [exact: entM | exact: entN].
- move=> ? E2 [P [Q [MP MQ ->]]] entE2 E2subPQ; exists E2, E2.
  split; last by rewrite setIid.
  + by apply: (subM _ _ MP) => // ? /E2subPQ [].
  + by apply: (subN _ _ MQ) => // ? /E2subPQ [].
- by exists (M0 `&` N0), M0, N0.
- move=> E /= [P [Q [MP MQ ->]]]; have entPQ : F (P `&` Q).
    by apply: filterI; [exact: entM | exact: entN].
  by (split; [apply: (subM _ _ MP) | apply: (subN _ _ MQ)]) => // ? [].
Qed.

HB.instance Definition _ := powerset_filter_from_filter.

End PowersetFilter.

Lemma near_small_set : \forall E \near powerset_filter_from, F E.
Proof. by exists F => //; split => //; exists setT; exact: filterT. Qed.

Lemma small_set_sub (E : set Y) : F E ->
  \forall E' \near powerset_filter_from, E' `<=` E.
Proof.
move=> entE; exists [set E' | F E' /\ E' `<=` E]; last by move=> ? [].
split; [by move=> E' [] | | by exists E; split].
by move=> E1 E2 [] ? subE ? ?; split => //; exact: subset_trans subE.
Qed.

Lemma near_powerset_filter_fromP (P : set Y -> Prop) :
  (forall A B, A `<=` B -> P B -> P A) ->
  (\forall U \near powerset_filter_from, P U) <-> exists2 U, F U & P U.
Proof.
move=> Psub; split=> [[M [FM ? [U MU]]] MsubP|[U FU PU]].
  by exists U; [exact: FM | exact: MsubP].
exists [set V | F V /\ V `<=` U]; last by move=> V [_] /Psub; exact.
split=> [E [] //| |]; last by exists U; split.
by move=> E1 E2 [F1 E1U F2 E2subE1]; split => //; exact: subset_trans E1U.
Qed.

Lemma powerset_filter_fromP C :
  F C -> powerset_filter_from [set W | F W /\ W `<=` C].
Proof.
move=> FC; exists [set W | F W /\ W `<=` C] => //; split; first by move=> ? [].
  by move=> A B [_ AC] FB /subset_trans/(_ AC).
by exists C; split.
Qed.

End NearSet.

Lemma near_powerset_map {T U : Type} (f : T -> U) (F : properFilterType T)
    (P : set U -> Prop) :
  (\forall y \near powerset_filter_from (f x @[x --> F]), P y) ->
  (\forall y \near powerset_filter_from F, P (f @` y)).
Proof.
move=> [] G /= [Gf Gs [D GD GP]].
have /= := Gf _ GD => FfD.
near=> M; apply: GP; apply: (Gs D) => //.
  apply: filterS; first exact: preimage_image.
  exact: (near (near_small_set _) M).
have : M `<=` f @^-1` D by exact: (near (small_set_sub FfD) M).
by move/image_subset/subset_trans; apply; exact: image_preimage_subset.
Unshelve. all: by end_near. Qed.


Lemma near_powerset_map_monoE {T U : Type} (f : T -> U) (F : properFilterType T)
    (P : set U -> Prop) :
  (forall X Y, X `<=` Y -> P Y -> P X) ->
  (\forall y \near powerset_filter_from F, P (f @` y)) =
  (\forall y \near powerset_filter_from (f x @[x --> F]), P y).
Proof.
move=> Pmono; rewrite propeqE; split; last exact: near_powerset_map.
case=> G /= [Gf Gs [D GD GP]].
have /= := Gf _ GD => FfD; have ffiD : fmap f F (f@` D).
  by rewrite /fmap /=; apply: filterS; first exact: preimage_image.
near=> M; have FfM : fmap f F M by exact: (near (near_small_set _) M).
apply: (@Pmono _ (f @` D)); first exact: (near (small_set_sub ffiD) M).
exact: GP.
Unshelve. all: by end_near. Qed.

Section PrincipalFilters.

Definition principal_filter {X : Type} (x : X) : set_system X :=
  globally [set x].

(** we introducing an alias for pointed types with principal filters *)
Definition principal_filter_type (P : Type) : Type := P.
HB.instance Definition _ (P : choiceType) :=
  Choice.copy (principal_filter_type P) P.
HB.instance Definition _ (P : pointedType) :=
  Pointed.on (principal_filter_type P).
HB.instance Definition _ (P : choiceType) :=
  hasNbhs.Build default_fdisp (principal_filter_type P) principal_filter.
HB.instance Definition _ (P : pointedType) :=
  Filtered.on (principal_filter_type P).

Lemma principal_filterP {X} (x : X) (W : set X) : principal_filter x W <-> W x.
Proof. by split=> [|? ? ->]; [exact|]. Qed.

Section PrincipalPFilter.
Context {X} (x : X).

Let principal_filter_proper : is_proper_filter (principal_filter x).
Proof. exact: globally_properfilter. Qed.

HB.instance Definition _ := principal_filter_proper.

End PrincipalPFilter.

HB.instance Definition _ :=
  hasNbhs.Build default_fdisp bool principal_filter.

End PrincipalFilters.

HB.mixin Record ProperFilter_isUltra T (F : set_system T) := {
  max_filter : forall G : set_system T,
    is_proper_filter G -> F `<=` G -> G = F :> set_system T
}.

#[short(type="ultraFilterType")]
HB.structure Definition UltraFilter T :=
  { F of ProperFilter T F & ProperFilter_isUltra T F }.

Definition ufilter_funclass {T} : ultraFilterType T -> (set T -> Prop)
  := fun x => x : set_system T.
Coercion ufilter_funclass : ultraFilterType >-> Funclass.

HB.factory Record isUltraFilter T (F : set_system T) : Prop := {
  filterT : F setT ;
  filterI : setI_closed F ;
  filterS : forall P Q : set T, P `<=` Q -> F P -> F Q ;
  filter_ex : forall A, F A -> A !=set0 ;
  max_filter : forall G : set_system T,
    is_proper_filter G -> F `<=` G -> G = F :> set_system T
}.
HB.builders Context T F & isUltraFilter T F.

HB.instance Definition _ :=
  isProperFilter.Build T F filterT filterI filterS filter_ex.
HB.instance Definition _ :=
  ProperFilter_isUltra.Build T F max_filter.

HB.end.

Notation is_ultrafilter := (isUltraFilter.axioms_ _).

Lemma pfilter_is_ultrafilter {T} {F : set_system T} :
  (forall G : set_system T,
    is_proper_filter G -> F `<=` G -> G = F :> set_system T) ->
  is_proper_filter F ->
  is_ultrafilter F.
Proof. by move=> + []. Qed.

Inductive ultrafilter_spec {T} (F : set_system T) : set_system T -> Prop :=
| IsUltraFilter (G : ultraFilterType T) : ultrafilter_spec F G.

Lemma ultrafilterP {T} (F : set_system T) :
  is_ultrafilter F -> ultrafilter_spec F F.
Proof.
move=> FP.
pose G := HB.pack_for (ultraFilterType T) (F : _ -> _) FP.
by have -> : F = G.
Qed.

Section UltraFilters.

Lemma ultraFilterLemma T (F : properFilterType T) :
  exists G : ultraFilterType T, F `<=` G.
Proof.
set filter_preordset :=
  ({G : set_system T & is_proper_filter G /\ F `<=` G}).
set preorder :=
  fun G1 G2 : {classic filter_preordset} => `[< projT1 G1 `<=` projT1 G2 >].
suff [G Gmax] : exists G : {classic filter_preordset}, premaximal preorder G.
  have [GF sFG] := projT2 G.
  suff [GT GI GS GP GU] : is_ultrafilter (projT1 G).
    have uax : UltraFilter.axioms_ (projT1 G) by [].
    by exists (UltraFilter.Pack uax).
  apply: pfilter_is_ultrafilter => // H /proper_filterP[{}H] sGH.
  have sFH : F `<=` H by apply: subset_trans sGH.
  pose Ho : {classic filter_preordset} :=
    existT _ (H :> set_system T) (conj (@is_proper_filterP _ _) sFH).
  have sHG : preorder Ho G.
    by move/asboolP in sGH; exact: (Gmax Ho sGH).
  by rewrite predeqE => A; split; [move/asboolP : sHG; exact|exact: sGH].
have sFF : F `<=` F by [].
have FF := is_proper_filterP F.
pose Fo : {classic filter_preordset} :=
  existT _ (F :> set_system T) (conj FF sFF).
apply: (ZL_preorder Fo).
- by move=> t; exact/asboolP.
- move=> r s t; rewrite /preorder => /asboolP sr /asboolP st.
  exact/asboolP/(subset_trans _ st).
- move=> A Atot; have [[G AG] | A0] := pselect (A !=set0); last first.
    exists Fo => G AG.
    by have /asboolP := A0; rewrite asbool_neg => /forallp_asboolPn /(_ G).
  have [[GFT GFI GFS GFP] sFG] := projT2 G.
  suff UAF : is_proper_filter (\bigcup_(H in A) projT1 H).
    have sFUA : F `<=` \bigcup_(H in A) projT1 H.
      by move=> B FB; exists G => //; exact: sFG.
    pose UAo : {classic filter_preordset} :=
      existT _ (\bigcup_(H in A) projT1 H :> set_system _) (conj UAF sFUA).
    exists UAo => H AH.
    by apply/asboolP => B HB /=; exists H.
  apply: filter_is_proper_filter.
    by move=> B [H AH HB]; have [[_ _ _ +] _] := projT2 H; apply.
  split; first by exists G => //; apply: GFT.
  + move=> B C [HB AHB HBB] [HC AHC HCC]; have [sHBC|sHCB] := Atot _ _ AHB AHC.
    * exists HC => //; have [[_ HCI _ _] _] := projT2 HC; apply: HCI HCC.
      by move/asboolP : sHBC; exact.
    * exists HB => //; have [[_ HBI _ _] _] := projT2 HB; apply: HBI HBB _.
      by move/asboolP : sHCB; exact.
  + move=> B C SBC [H AH HB]; exists H => //; have [[_ _ HS _] _] := projT2 H.
    exact: HS HB.
Qed.

Lemma filter_image (T U : Type) (f : T -> U) (F : filterType T) :
  f @` setT = setT -> is_filter [set f @` A | A in F].
Proof.
move=> fsurj; split.
- by exists setT => //; apply: filterT.
- move=> _ _ [A FA <-] [B FB <-].
  exists (f @^-1` (f @` A `&` f @` B)); last by rewrite image_preimage.
  have sAB : A `&` B `<=` f @^-1` (f @` A `&` f @` B).
    by move=> x [Ax Bx]; split; exists x.
  by apply: filterS sAB _; apply: filterI.
- move=> A B sAB [C FC fC_eqA].
  exists (f @^-1` B); last by rewrite image_preimage.
  by apply: filterS FC => p Cp; apply: sAB; rewrite -fC_eqA; exists p.
Qed.

Lemma proper_image (T U : Type) (f : T -> U) (F : properFilterType T) :
  f @` setT = setT -> is_proper_filter [set f @` A | A in F].
Proof.
move=> fsurj; apply: filter_is_proper_filter; last exact: filter_image.
by move=> _ [A FA <-]; have /filter_ex [p Ap] := FA; exists (f p), p.
Qed.

Section PrincipalUltra.
Context {T : Type} (x : T).

Let principal_filter_ultra : is_ultrafilter (principal_filter x).
Proof.
split=> //; [exact: filterI|exact: filterS|exact: filter_ex|].
move=> G [GT GI GS GP] FG.
rewrite eqEsubset; split => // U GU; apply/principal_filterP.
have /(GI _ _ GU): G [set x] by exact/FG/principal_filterP.
rewrite setIC set1I; case: ifPn; first by rewrite inE.
by move=> _ /GP[].
Qed.

HB.instance Definition _ := principal_filter_ultra.

End PrincipalUltra.

Lemma in_ultra_setVsetC T (F : ultraFilterType T) (A : set T) :
  F A \/ F (~` A).
Proof.
case: (pselect (F (~` A))) => [|nFnA]; first by right.
left; suff : is_proper_filter (filter_from (F `|` [set A `&` B | B in F]) id).
  move=> /max_filter => /(_ F) hF.
  change (UltraFilter.sort F A); rewrite -hF.
    by move=> B FB; exists B => //; left.
  by exists A => //; right; exists setT; [exact: filterT|rewrite setIT].
apply: filter_from_proper; last first.
  move=> B [|[C FC <-]]; first exact: filter_ex.
  apply: contrapT => /asboolP; rewrite asbool_neg => /forallp_asboolPn AC0.
  by apply: nFnA; apply: filterS FC => p Cp Ap; exact: (AC0 p).
apply: filter_from_filter.
  by exists A; right; exists setT; [exact: filterT|rewrite setIT].
move=> B C [FB|[DB FDB <-]].
  move=> [FC|[DC FDC <-]]; first by exists (B `&` C)=> //; left; exact: filterI.
  exists (A `&` (B `&` DC)); last by rewrite setICA.
  by right; exists (B `&` DC) => //; exact: filterI.
move=> [FC|[DC FDC <-]].
  exists (A `&` (DB `&` C)); last by rewrite setIA.
  by right; exists (DB `&` C) => //; exact: filterI.
exists (A `&` (DB `&` DC)); last by move=> ??; rewrite setIACA setIid.
by right; exists (DB `&` DC) => //; exact: filterI.
Qed.

Lemma ultra_setVsetCP T (F : set_system T) :
  is_ultrafilter F <-> (is_proper_filter F /\ (forall A, F A \/ F (~` A))).
Proof.
split=> [uF|].
  split; first by case: uF.
  pose G : ultraFilterType T := HB.pack (F : _ -> Prop) uF.
  have -> : F = G by [] => A.
  exact: in_ultra_setVsetC.
move=> [pF hV].
apply: pfilter_is_ultrafilter => // G /proper_filterP[{}G] FG.
apply/seteqP; split=> // A GA.
case: (hV A) => // /FG /filterI /(_ GA).
by rewrite setICl => /filter_not_empty.
Qed.

Lemma ultra_image (T U : Type) (f : T -> U) (F : ultraFilterType T) :
  f @` setT = setT -> is_ultrafilter [set f @` A | A in F].
Proof.
move=> fsurj; apply/ultra_setVsetCP; split.
  exact: proper_image.
move=> A /=.
case: (@in_ultra_setVsetC _ F (f @^-1` A)) => [FfA|FnfA].
- by left; exists (f @^-1` A) => //; exact: image_preimage.
- by right; exists (f @^-1` ~` A) => //; exact: image_preimage.
Qed.

End UltraFilters.

Section filter_supremums.

Section SmallestFilter.
Context {T} (F : set_system T).

Let smallest_filter_filter : is_filter (smallest is_filter F).
Proof.
split.
- by move=> _ [/filterP[G] _]; exact: filterT.
- move=> ? ? sFP sFQ _ [/filterP[?] ?]. 
  by apply: filterI; [exact: sFP | exact: sFQ].
- by move=> ? ? /filterS + sFP _ [/filterP[?] ?]; apply; exact: sFP.
Qed.

HB.instance Definition _ := smallest_filter_filter.

End SmallestFilter.

Fixpoint filterI_iter {T : Type} (F : set_system T) (n : nat) :=
  if n is m.+1
  then [set P `&` Q |
    P in filterI_iter F m & Q in filterI_iter F m]
  else setT |` F.

Lemma filterI_iter_sub {T : Type} (F : set_system T) :
  {homo filterI_iter F : i j / (i <= j)%N >-> i `<=` j}.
Proof.
move=> + j; elim: j; first by move=> i; rewrite leqn0 => /eqP ->.
move=> j IH i; rewrite leq_eqVlt => /predU1P[->//|].
by move=> /IH/subset_trans; apply=> A ?; do 2 exists A => //; rewrite setIid.
Qed.

Lemma filterI_iterE {T : Type} (F : set_system T) :
  smallest is_filter F = filter_from (\bigcup_n (filterI_iter F n)) id.
Proof.
rewrite eqEsubset; split.
  apply: smallest_sub; first last.
    by move=> A FA; exists A => //; exists O => //; right.
  apply: filter_from_filter; first by exists setT; exists O => //; left.
  move=> P Q [i _ sFP] [j _ sFQ]; exists (P `&` Q) => //.
  exists (maxn i j).+1 => //=; exists P.
    by apply: filterI_iter_sub; first exact: leq_maxl.
  by exists Q => //; apply: filterI_iter_sub; first exact: leq_maxr.
move=> + [+ [n _]]; elim: n => [A B|n IH/= A B].
  move=> [-> /[!(@subTset T)] ->|]; first exact: filterT.
  by move=> FB /filterS; apply; apply: sub_gen_smallest.
move=> [P sFP] [Q sFQ] PQB /filterS; apply; rewrite -PQB.
by apply: (filterI _ _); [exact: (IH _ _ sFP)|exact: (IH _ _ sFQ)].
Qed.

Definition open_finI_from (I : choiceType) T (D : set I) (f : I -> set T) :=
  [set \bigcap_(i in [set` D']) f i |
    D' in [set A : {fset I} | {subset A <= D}]].

Lemma open_finI_from_cover (I : choiceType) T (D : set I) (f : I -> set T) :
  \bigcup_(A in open_finI_from D f) A = setT.
Proof.
rewrite predeqE => t; split=> // _; exists setT => //.
by exists fset0 => //; rewrite set_fset0 bigcap_set0.
Qed.

Lemma open_finI_from1 (I : choiceType) T (D : set I) (f : I -> set T) i :
  D i -> open_finI_from D f (f i).
Proof.
move=> Di; exists [fset i]%fset; first by move=> ?; rewrite !inE => /eqP ->.
by rewrite bigcap_fset big_seq_fset1.
Qed.

Lemma open_finI_from_countable (I : pointedType) T (D : set I)
    (f : I -> set T) :
  countable D -> countable (open_finI_from D f).
Proof.
move=> ?; apply: (card_le_trans (card_image_le _ _)).
exact: fset_subset_countable.
Qed.

Lemma open_finI_fromI {I : choiceType} {T} D (f : I -> set T) :
  setI_closed (open_finI_from D f).
Proof.
move=> A B; case=> N ND <- [M MD <-]; exists (N `|` M)%fset.
  by move=> ?; rewrite inE => /orP[/ND | /MD].
by rewrite -bigcap_setU set_fsetU.
Qed.

Lemma filterI_iter_finI {I : choiceType} T D (f : I -> set T) :
  open_finI_from D f = \bigcup_n (filterI_iter (f @` D) n).
Proof.
rewrite eqEsubset; split.
  move=> A [N /= + <-]; have /finite_setP[n] := finite_fset N; elim: n N.
    move=> ?; rewrite II0 card_eq0 => /eqP -> _; rewrite bigcap_set0.
    by exists O => //; left.
  move=> n IH N /eq_cardSP[x Ax + ND]; rewrite -set_fsetD1 => Nxn.
  have NxD : {subset (N `\ x)%fset <= D}.
    by move=> ?; rewrite ?inE => /andP [_ /ND /set_mem].
  have [r _ xr] := IH _ Nxn NxD; exists r.+1 => //; exists (f x).
    apply: (@filterI_iter_sub _ _ O) => //; right; exists x => //.
    by rewrite -inE; apply: ND.
  exists (\bigcap_(i in [set` (N `\ x)%fset]) f i) => //.
  by rewrite -bigcap_setU1 set_fsetD1 setD1K.
move=> A [n _]; elim: n A.
  (move=> a [-> |[i Di <-]]; [exists fset0 | exists [fset i]%fset]) => //.
  - by rewrite set_fset0 bigcap_set0.
  - by move=> ?; rewrite !inE => /eqP ->.
  - by rewrite set_fset1 bigcap_set1.
by move=> n IH A /= [B snB [C snC <-]]; apply: open_finI_fromI; exact: IH.
Qed.

Lemma smallest_filter_finI {I T : choiceType} (D : set I) (f : I -> set T) :
  filter_from (open_finI_from D f) id = smallest is_filter (f @` D).
Proof. by rewrite filterI_iter_finI filterI_iterE. Qed.

End filter_supremums.
#[deprecated(since="mathcomp-analysis 1.17.0", use=open_finI_from)]
Notation finI_from := open_finI_from (only parsing).
#[deprecated(since="mathcomp-analysis 1.17.0", use=open_finI_from_cover)]
Notation finI_from_cover := open_finI_from_cover (only parsing).
#[deprecated(since="mathcomp-analysis 1.17.0", use=open_finI_from1)]
Notation finI_from1 := open_finI_from1 (only parsing).
#[deprecated(since="mathcomp-analysis 1.17.0", use=open_finI_from_countable)]
Notation finI_from_countable := open_finI_from_countable (only parsing).
#[deprecated(since="mathcomp-analysis 1.17.0", use=open_finI_fromI)]
Notation finI_fromI := open_finI_fromI (only parsing). 

Definition finI (I : choiceType) T (D : set I) (f : I -> set T) :=
  forall D' : {fset I}, {subset D' <= D} ->
  \bigcap_(i in [set i | i \in D']) f i !=set0.

Lemma finI_filter (I : choiceType) T (D : set I) (f : I -> set T) :
  finI D f -> is_proper_filter (filter_from (open_finI_from D f) id).
Proof.
move=> finIf; apply: (filter_from_proper (filter_from_filter _ _)).
- by exists setT; exists fset0 => //; rewrite predeqE.
- move=> A B [DA sDA IfA] [DB sDB IfB]; exists (A `&` B) => //.
  exists (DA `|` DB)%fset.
    by move=> ?; rewrite inE => /orP [/sDA|/sDB].
  rewrite -IfA -IfB predeqE => p; split=> [Ifp|[IfAp IfBp] i].
    by split=> i Di; apply: Ifp; rewrite /= inE Di // orbC.
  by rewrite /= inE => /orP []; [apply: IfAp|apply: IfBp].
- by move=> _ [?? <-]; apply: finIf.
Qed.

Lemma filter_finI (T : choiceType) (F : properFilterType T) (D : set_system T)
  (f : set T -> set T) :
  (forall A, D A -> F (f A)) -> finI D f.
Proof.
move=> sDFf D' sD; apply: (@filter_ex _ F); apply: (@filter_bigI _ _ _ _ F).
by move=> A /sD; rewrite inE => /sDFf.
Qed.

Lemma meets_globallyl T (A : set T) G :
  globally A `#` G = forall B, G B -> A `&` B !=set0.
Proof.
rewrite propeqE; split => [/(_ _ _ (fun=> id))//|clA A' B sA].
by move=> /clA; apply: subsetI_neq0.
Qed.

Lemma meets_globallyr T F (B : set T) :
  F `#` globally B = forall A, F A -> A `&` B !=set0.
Proof.
by rewrite meetsC meets_globallyl; under eq_forall do rewrite setIC.
Qed.

Lemma meetsxx T (F : filterType T) : F `#` F = (~ (F set0)).
Proof.
rewrite propeqE; split => [FmF F0|]; first by have [x []] := FmF _ _ F0 F0.
move=> FN0 A B /filterI FAI {}/FAI FAB; apply/set0P/eqP => AB0.
by rewrite AB0 in FAB.
Qed.

Lemma proper_meetsxx T (F : properFilterType T) : F `#` F.
Proof. by rewrite meetsxx. Qed.
