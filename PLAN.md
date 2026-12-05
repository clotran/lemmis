# Lemmis: the plan

**Queued after clotran 1.0.** This plan holds what was decided on
2026-10-18 so nothing is lost; work starts when its turn comes (clotran's
PLAN.md step 38), not before.

James, 2026-10-18: "make an interpreted/compiled fortran-like language,
except we also have clojure idioms in it. Like -> and ->> ... So that
people can approach it and not be paren-weinies"; "one beautiful thing
about fortran is that it only has one loop, the do loop"; "make it
fortran compatible, but extend it? not in the stupid way that c++ is on
c, but something actually elegant"; "we want clojure laziness and
immutability to shine through as well".

Precedent: FORMAC (Sammet, IBM, 1962-64) extended FORTRAN IV and
translated to it; Julia read Fortran-like text into Lisp data through a
Lisp (femtolisp); Elixir's `|>` is Clojure's `->`. Many friendlier
syntaxes over Lisp (sweet-expressions, wisp) never caught on: what makes
one used is error messages, docs and editors in its own terms, not the
parser.

## Lemmis is clotran

James, 2026-10-19: "I want lemmis to still be clotran, just with fortran
syntax. Libraries should work the same." A Lemmis file reads into Clojure
forms, which clotran evaluates; nothing else changes. Libraries, in three
tiers:

1. clotran libraries (`.cljf`, those using `fortran/` arrays and Fortran
   packages among them) work in Lemmis as in clotran; clotran's
   ahead-of-time compiler also translates them to Fortran modules that
   Lemmis code, or plain Fortran, uses directly (James: "clotran will
   translate to fortran which can be used in lemmis").
2. Pure Clojure libraries (`.clj`, `.cljc`, no Java interop), fetched as
   source by `:git/url` and `:git/sha`, work too, as they do in clotran.
3. Clojure libraries that use Java interop, and Maven jars, do not:
   clotran has no JVM and does not emulate one (its DEVIATIONS and
   PACKAGES.md say so).

## Compilation: Fortran first, clotran underneath (James, 2026-11-21)

A Lemmis program compiles to Fortran; it does not have to run through clotran.
- **Valid Fortran passes through unchanged** to gfortran/flang. The rule
  (valid Fortran keeps its meaning) then holds by construction, not by a
  conservativity proof.
- **Most extensions translate to plain Fortran** (a `->>` pipeline over arrays
  to loops or array expressions, `val` to a typed local, `do x in coll` to a DO).
  Most programs hoist to tier A (clotran's term: plain Fortran at Fortran's
  speed). What cannot (lazy sequences, values of several types) is tier B: Fortran
  calling clotran's runtime, as clotran's own compiler does.
- **Compiler hints**, as clotran gives: the compiler says which tier each
  function landed in and why (an unknown type, a lazy value, a boxed compare),
  and what to add (a declaration) to hoist it to tier A.
- **Two paths, one oracle.** Source to Fortran directly, and source to Clojure
  forms run by clotran, must agree: the fuzzer compares them, with flang and
  gfortran underneath. This replaces the Stage B proofs (see model/WRAPUP.md).
- **Spike, 2026-11-21 (clotran's `compile --report/--pure` on 7 hand-mapped
  functions): reuse the machinery, not the typer.** Reusable: the tier report
  and its hints (N001, B001, `explain`), the fusion of map/filter/reduce into
  one DO loop, `build --pure`, the pure-check/fuzz harness. Not reusable as is:
  (a) its lattice is long/double/bool/1-D arrays/strings/records (no kinds,
  rank > 1, complex, character(len), derived types) and parameter types are
  hint-or-guess-and-specialise (up to 8 versions), not Fortran's declarations;
  (b) its arithmetic is Clojure's (overflow-checked `cl_mul`, `error stop` on
  bounds, 0-based arrays), not Fortran's; (c) `--report` says tier A where
  `--pure` declines (a mixed-type if; and a `^doubles`-hinted array function:
  "an array as a loop local"). So the Lemmis typer is Lemmis's own, from Stage
  A's types and kinds, with Fortran's declarations and promotion rules; the
  translator is source-to-Fortran, borrowing the tier-report format and the
  fusion strategy.
- (Terms: "tier A/B" is clotran's compile tiers; "Tier 1/2" in COORDINATION.md is
  the proof scope. They are unrelated.)

## The require hook on the compiled path (2026-11-24)

`use m` on the Fortran path (lemmis.typer `import-uses`): m is looked up as `a/b.lms` under the file's root
(its path without its module name's path) and `opts :roots`, checked as a unit of its own, and, when it is a
module with every procedure tier A, its public procedures and parameters (Fortran's access: `private`,
`public`, per-name) enter the importing unit's names under their local names (`only` lists, renames, a whole
module with renames). A call of one is typed from its signature (15.5.2's checks), stays tier A, and the output
has a `use` of the module with the dotted name's dots as `_`; `to-fortran-all` writes the modules it uses
first. A module with a tier-B procedure cannot be built as Fortran: its names stay B004, and the help names
that module and the procedures to fix. A `use` of a clotran
namespace (a .cljf found as the require hook finds it) is typed from clotran.purefort's interface for that file
(`:interface`: generic name to versions, `:ts` the argument types, `:ret`, `:fpure`): the call picks the
version by the actual types (Fortran's generic resolution), none that fits is B004 with the versions listed, a
`pure` caller of a function the compiler did not write `pure` is a Fortran error, and the output holds clotran's
support module once and the namespace's module (`!@clotran` lines mark them so the oracle builds them with
clotran's flags, not -pedantic). (My first claim, that clotran's compiler never writes a module a Lemmis file could
use, was wrong: the "private format" in compiler.cljf is the .mod file of the runtime in the library path;
`--pure` has always written an ordinary module.) The other direction: clotran.lmsface finds the Lemmis modules a
`.cljf` requires, asks lemmis.fortran/interface (functions whose dummies are intent(in) scalars or assumed-shape
rank-1 arrays of a kind clotran has, result a scalar), and tiers/purefort treat the calls as tier A and call the
module; the Lemmis module's Fortran goes into the output before the namespace's. Not yet: a Lemmis subroutine
called from clotran (no clotran counterpart for intent(out)), a clotran function calling another .cljf
namespace's pure module (purefort resolves calls within the file it compiles only), strings and records across
the seam, a procedure-level `use`, module variables (v0 refuses them), and an imported kind constant (the reader
refuses `real(dp)` with an imported `dp`). Checks: the
two-path oracle over test/multi (mu_cljf for a clotran namespace) and a fuzz arm that moves the generator's helpers into `nm.lib`
(whole, or an only list), typer-errors for a private or missing name, a clash, a cycle and an imported printing
function, a report for a used tier-B module, test/to_clotran.bb (clotran calling Lemmis: corpus and fuzz), 10 mutation rules.

## Macros and the compiler layer (James, 2026-11-24)

Lemmis is a layer on top of Fortran, and the transpiler is the compiler: a program is read, macro-expanded,
typed (Fortran's declarations), lowered to Fortran, and built by gfortran or flang. The interpreter
(clotran) is used at compile time and not at run time, so a macro may be any Lemmis or Clojure code.

- **Staging.** A macro runs at compile time on the interpreted path (the reader's forms, run by clotran),
  and returns a Lemmis syntax tree, which the typer and the Fortran emitter then see as if it had been
  written. Macros therefore cost nothing in the program, and need no runtime in tier A.
- **Hygiene is not free, and Clojure's is not Scheme's.** Clojure's syntax-quote qualifies symbols and
  makes auto-gensyms; that is hygiene by convention, not by construction. Lemmis can do better than
  convention, because Fortran gives a construct that makes scope explicit: a macro that introduces
  locals expands to a `block ... end block` (F2008), whose declarations are local to it, so an
  introduced name can neither capture nor be captured by the user's. Where a block is not allowed (a
  declaration or specification macro), names are renamed to unused ones (gensym), as in Clojure.
- **Three kinds of macro, because Fortran has statements and expressions.** An expression macro
  (`->`, `->>`, `as->`, `cond->`, `some->` where the types allow, `and`, `or`) expands to an expression, with
  helper functions where Fortran needs a statement (as pipelines already do); a statement macro
  (`when`, `dotimes`, `doseq`, `if-let`) expands to statements, with its own `block`; a declaration
  macro expands to specification statements (a derived type for a record).
- **First slice**: syntax-only macros over the typed forms already there (threading, `when`, `dotimes`,
  `doseq` over an array, `cond` and `case` as `select case`), each with a two-path oracle case, then
  user-written macros through the interpreted path, then the macro table checked by the same fuzzer.
- **Concurrency and accelerators** are a later layer and a different oracle (the clotran runtime's proofs
  do not cover transpiled code). Fortran's own mechanisms are the target: `do concurrent` and OpenMP for
  local parallelism, coarrays and teams for remote images (James: "local" and "remote" threads), and
  OpenMP target or OpenACC (supported by flang and gfortran) for GPUs, from the same tier-A Fortran.
  CUDA Fortran is nvfortran only, and OpenCL has no Fortran target, so an OpenCL path would be a
  kernel emitter from the tier-A subset, not a use of the Fortran compiler.

### Macro syntax and `lemmis expand` (designed with James, 2026-11-24; first slice built: src/lemmis/macro.cljf)

Settled in conversation, in the order they are to be built (the require interchange first, then these):

- **Two kinds, as Rust has them.** *Pattern* macros (a pattern and the code it becomes, no quoting operators; hygienic
  by construction, as Scheme's syntax-rules and Rust's macro_rules) for the common case, then *procedural* macros (code
  that builds a syntax tree, where the parens come back) for what must compute. Both run at compile time on the
  interpreted path; the macro's own code has no tier, only its expansion does.
- **The header says where the macro may appear**: `macro stmt when(test, body...)`, `macro expr ->(x, f(args...), rest...)`,
  `macro decl ...`. `macro name(...)` is text Fortran rejects (two names before a parenthesis), so it passes the
  extension rule; the grammar check must confirm each spelling. The body is the Fortran it generates, the parameters
  are holes, `name...` takes the rest; rules are tried in order and the first match wins, so `->` is defined by
  recursion (x; x, f(args...), rest...; x, f, rest...) with no reduce.
- **Hygiene** (Rust's mixed-site: locals hygienic, items not): a statement macro that introduces locals expands to
  `block ... end block`, whose declarations are local by construction. Watch the user-supplied bound in
  `dotimes(i, n, ...)`: `n` must be evaluated outside the block (`associate (m => n)`), or `dotimes(i, i)` reads the
  block's `i`.
- **What an expression macro cannot do**: put a statement in an expression, so `some->` and `cond->` (which need a
  temporary) lift it into a helper function, which needs a declared result type; macros cannot ask for types in the
  first slice, so those two wait for type-aware expansion (Template Haskell's reify; Fortran declares every type, so
  Lemmis could). No reader macros, no new operators; recursion has a depth limit.
- **`lemmis expand FILE.lms[:LINE] [--once] [--tier] [--fortran]`**: the Lemmis after expansion, each form commented with
  its call site and the rule that matched; `--tier` adds each node's tier and hint (the report, with provenance);
  `--fortran` the emitted Fortran. It builds and runs nothing; pattern macros are safe to expand, procedural ones
  run code.
- **Provenance**: every expanded node keeps the span of its call site (Rust's spans), so the tier report's hint points
  at the line the user wrote ("->> expands to a lazy map: tier B, B001"), not at generated code. This must land with
  the macro stage, not after it. An expansion that fails to type is reported at the call, with the expansion under it.
- **Also from Rust**: `derive`/attribute macros on derived types (Fortran types have no equality, printing or copying;
  the declaration-macro kind), the same two-path oracle for each macro, and the build-time-code caveat (a procedural
  macro in a library runs on the builder's machine).
- **First slice**: the pattern form with `when`, `->`, `->>` in a prelude `.lms` checked against the current
  built-in pipelines, then `dotimes`, `doseq`, `cond`, `case`, then user macros, then procedural.

## The rule

**Every valid Fortran program means exactly what Fortran says. Every
extension is syntax Fortran rejects.** Nothing of Fortran changes
meaning (C++'s mistake over C); extensions live only where Fortran had
nothing (TypeScript over JavaScript). "Is this valid Fortran?" is
decided mechanically, by the standard's grammar and flang (below).

James, 2026-10-18: "I want to keep the c++ convention of any valid c
program is also a valid c++ program ... I think it's a good restraint."
Kept more strictly than C++ kept it: C++ broke it in places (`new` and
`class` as names, `void*` conversions) and some programs valid in both
mean different things (`sizeof('a')`); Lemmis's rule is the same
*meaning*, not only acceptance, and Stage B proves it.

**Fortran has no reserved words.** `val`, `fn`, `do`, `if` can all be
names in valid Fortran (`val = 3`, `fn(x)`), so no extension may make a
word a keyword: an extension is recognized only where the text is not
valid Fortran -- `val xs = ...` (two names before `=`), `fn(x) x * x
end` (nothing valid follows `fn(x)` so). Every extension passes that
test, and the grammar theorem (Stage B, 4) checks all of them.

## Two kinds of value, and an explicit crossing

- **Fortran's declarations keep Fortran's meaning**: `real :: x(100)` is
  a mutable, eager, 1-based array; a hot loop stays plain Fortran and
  compiles as Fortran.
- **Everything new is Clojure's, immutable and lazy by default**: a
  binding in the new syntax (`val xs = ...`) is a persistent value;
  pipelines are lazy, so an infinite sequence is fine; functions defined
  in the new syntax are `pure` by default -- Fortran's own keyword, which
  means the same.
- **The crossing is explicit, never silent**: a lazy sequence becomes a
  Fortran array with `into(array)`, realised then; a Fortran array
  becomes a value by copying, so a later write cannot change a value
  someone holds -- as Clojure's transients keep mutation visible.

## The syntax, so far

- Pipelines, prefix: `->> coords map(norm) filter(positive?) sum`, and
  `->` for the first argument. Stages are calls without their threaded
  argument.
- One loop, extended rather than joined by another: `do x in coll`
  walks a sequence, lazily, beside Fortran's `do i = 1, n`, `do while`
  and `do concurrent`; `exit` and `cycle` as in Fortran.
- Collections: `[1, 2, 3]` is already a Fortran array constructor, so it
  stays one; persistent collections are `#[1, 2, 3]` (vector) and
  `#{:a 1, :b 2}` (map). Keywords `:a`; names may hold `?` (see Names).
- Every Clojure function and macro, and every clotran package, callable
  as `f(args)`.
- Lambdas, which Fortran has not (internal procedures cannot outlive
  their host; procedure pointers name procedures): real closures, passed,
  returned and stored, collected when unused. Syntax open, Fortran-
  invalid either way (`=>` is taken, pointer assignment and renames):
  `fn(x) x * x end`, as Fortran's `function ... end` reads, and a short
  form for one-liners (Clojure's `#(% * %)`). A lambda captures values,
  not Fortran variables -- a mutable array it closes over is copied,
  the crossing rule -- so it is safe to hand to `map`, another thread, or
  a lazy sequence that runs later.
- The file extension is `.lms` (James, 2026-11-01; `.lem` is Cambridge's
  Lem).
- Open: `val` versus another word, how a macro is written in Lemmis
  (a quoting form, as Julia's `:( )` and `$`), comments (`!` as Fortran).

## Names

James, 2026-11-01: "Lemmis is Fortran++" -- a Fortran program is a Lemmis
program, not the other way round, so Lemmis takes what Fortran rejects
and nothing Fortran accepts. Checked with gfortran and flang, both
agreeing:

| Text | Fortran says | So in Lemmis |
|---|---|---|
| `not-empty` | `not` minus `empty` | stays subtraction |
| `a.b.c` | the defined operator `.b.` on `a`, `c` | stays the operator |
| `swap!(a, f)` | `swap`, then a comment | stays a comment |
| `empty?` | rejected, in any name | a name |
| `` `not-empty` `` | rejected (a backtick does not scan) | a name |
| `use clojure.string` | rejected | a namespace |

The rules:

1. **`?` is a name character**, bare anywhere: `empty?(s)`, `some?(x)`.
2. **Any other Clojure name is written in backticks**, exactly as Clojure
   spells it: `` `not-empty`(s) ``, `` `swap!`(a, f) ``,
   `` `clojure.string/join`(", ", xs) ``. One rule, no guessing, never
   Fortran.
3. **A namespace is dotted in `use`**: `use clojure.string, only: join`,
   then `join(", ", xs)` bare.
4. **No `_` for `-`**: `not_empty` is the name `not_empty`. A guessed
   translation answers silently wrong when a Clojure name does hold `_`.

**Into Fortran.** Most Lemmis is expected to compile to tier 1 Fortran
modules (James, 2026-11-01), so these names are what a plain Fortran
caller sees, and are an API: stable, readable, injective. A name that is
already a Fortran name stays itself. Any other is spelled with readable
escapes: `empty?` is `empty_qmark_`, `not-empty` is `not_dash_empty`,
`swap!` is `swap_bang_`, and `.`/`/` in a qualified name are `_dot_`/
`_slash_`. Two names of a module that spell alike are a compile error.
A spelling past Fortran's 63 characters is cut, with a short hash of the
whole name appended. Shared with clotran's compiler, so a `.cljf` and a
`.lms` library export alike. The escape table is a model, proved
injective on the names it does not refuse.

## Oracles

As for clotran, nothing is checked by eye:
- **The grammar**: the Fortran 2023 draft standard (J3/24-007), whose
  syntax rules are numbered (R201, ...); our grammar cites them.
- **Parsing**: flang, whose parser was transcribed from those rules
  (`parse-tree.h`) -- `flang -fc1 -fdebug-dump-parse-tree-no-sema` on the
  same file must give our tree's structure, for the Fortran subset.
- **Meaning, Fortran**: gfortran and flang compile the same program;
  ours must print what they print.
- **Meaning, extensions**: each desugars to Clojure forms; `clj` runs
  them.
- **A fuzzer**: random programs in the subset through all three; every
  disagreement a regression case.
- **Conformance**: NIST's FCVS (the FORTRAN 77 validation suite, public
  domain); passing more of it over time is the compatibility score.

## Verification: Fortran first, then Lemmis on it

Two stages, in order. The first stands on its own: a machine-checked
definition of the Fortran scientists write, which hardly exists
anywhere (C, Java and ML have serious formal semantics; Fortran, the
oldest of them still in heavy use, very little). The second makes Lemmis
a proved extension of it. The books live in `model/` here, as clotran's
do, certified by ACL2; Kestrel's ACL2 books (a verified-grammar library
for ABNF, formal semantics of C, Java and Yul, ATC generating C from
ACL2) are the examples to learn from.

**Stage A -- Fortran in ACL2.**
1. *The grammar*: the subset's syntax rules from the standard (J3/24-007),
   each citing its R-number, as an ACL2 grammar; a parser proved to
   accept exactly that grammar.
2. *The meaning*: an executable ACL2 model of the subset -- values and
   their kinds, arrays and their bounds, assignment, `do`, `if`,
   procedures and their arguments (intent, `pure`), modules, the
   intrinsics used most.
3. *Checked against the compilers*: the model runs the oracle programs
   and the fuzzer's, and prints what gfortran and flang print; FCVS
   cases join as the subset grows. Where gfortran and flang disagree,
   the standard decides, and the model says which follows it.

   *The math intrinsics* (James, 2026-11-14). The standard makes SIN,
   EXP, LOG and the rest "a processor-dependent approximation" with no
   accuracy requirement; the model must still let people reason about
   the math. So each is an encapsulated function constrained by an
   accuracy property: the result is within N roundings of the true value
   (N a named parameter; N = 1/2 is correctly rounded), the true value
   pinned by rational enclosures (Taylor series with remainder), no
   reals, no defaxiom. Theorems hold on every processor meeting N. The
   attached executable (defattach) is the correctly rounded one, so the
   rule a user reasons with is "every operation is the exact value,
   rounded once", as IEEE gives + - * / and SQRT. Against gfortran and
   flang these intrinsics compare within 1 ulp; where a compiler's libm
   is off and the model is correctly rounded, the model is right.

**Stage B -- Lemmis as a conservative extension.**
4. *The extended grammar*: Stage A's plus the extensions, and the
   theorem that keeps the rule -- every program the Fortran grammar
   accepts parses identically under Lemmis's; the extensions never
   collide with Fortran.
5. *The extended meaning*: Lemmis's model, and the theorem that it is
   conservative -- on a Fortran program, Lemmis's meaning is Stage A's
   meaning, step for step.
6. *The extensions*: each desugaring to Clojure forms proved to preserve
   meaning (against clotran's VM model for the core of Clojure).
7. *The crossing*: an array copied into a value is unaffected by later
   writes; a lazy sequence realised into an array holds the same values.
8. *Defined operators* (James, 2026-10-19; designed, not started). Fortran's
   own defined-operator syntax, `.name.` (R1003 defined-unary-op, R1023
   defined-binary-op), is already valid Fortran: no new grammar, so
   theorem 4 covers it as it stands. In Lemmis `a .conj. b` and
   `.not_empty. s` are the Clojure function of that name applied to
   clotran values -- no `interface operator(...)` block per type, since
   clotran values carry their types and the analyzer already knows them.
   The intrinsic operators (+, ==, //, ...) keep exactly Fortran's meaning
   on Fortran types and take a Clojure meaning only on Clojure values
   (`v // w` concatenates two vectors); that is what keeps the meaning
   conservative, and theorem 5 must cover it. Theorem 6 covers the
   desugaring `a .f. b` -> `(f a b)`.
   Open, not decided:
   - names: a Fortran name holds no `?` or `-`, so `.empty?.` cannot be
     written. A proposal: `_` reads as `-`, and a trailing `_p` as `?`
     (`.not_empty.` -> not-empty, `.empty_p.` -> empty?); and how a
     program picks the namespace (a `use` of the namespace, as of a
     module, is one candidate);
   - precedence: a defined binary operator binds loosest (R1023), a
     defined unary one tightest (R1003); keep both;
   - what a Lemmis module compiled to Fortran exports to a plain Fortran
     caller: there an interface block over type(value) would be
     generated.

Said plainly: gfortran and flang underneath are not verified, nor are
clotran's builtins' answers (clj decides those); what is proved is the
languages' definitions -- Fortran's subset, then Lemmis -- and clotran's
machine. Stage A is worth publishing on its own when it is solid.

## Scope

All of standard Fortran (James, 2026-11-01: "any Fortran program is valid
lemmis"), fixed form, GO TO and FORMAT included, as theorem 4 requires.
The order is the scientists' first: free form, modules, procedures,
arrays, the loops, `pure` and `elemental`, the intrinsics most used;
then fixed form, GO TO, FORMAT and the rest of I/O (under way on branch
`wip/fixed-form-goto-format`); coarrays last.

9. *Real-number meaning and floating-point error bounds* (James,
   2026-11-14; after Stage A). A Lemmis program has a meaning over the
   reals, where its science is stated and proved (a solver converges,
   energy is conserved), and a theorem bounds how far the floating-point
   program strays from it, built on Stage A's accuracy properties. People
   reason about the math; the bound carries it to the machine.

## Milestones, in order

James, 2026-11-01: the proofs come first -- "we need to make sure any
Fortran program is valid lemmis" -- and `require` works as soon as they
hold, before any extension.

James, 2026-11-11, the lane order for milestones 1 and 2: finish
milestone 2's stobj layer (statements, the g-st-fn theorem,
hpg-spush-fortran-correct as its instance), then Stage A to the end
(first the derived-type gap -- SCOPE's grammar has no derived types
while fsem's components back the stobj proofs -- then COMPLEX and the
other "part" rows, theorems 1-3), then the rest of milestone 2 (values
and the runtime shims, acl2-fortran printing g-module's output). No
extension starts before Stage A is done.

1. Stage A: Fortran in ACL2 (theorems 1-3), under way in `model/`.
2. clotran's generator proved (James, 2026-11-03), alongside theorem 4.
   Stage A's first slice, fsyn and fsem, is exactly the Fortran that
   clotran's `scripts/acl2-fortran` emits for `src/f/gen/*`, and today
   that translation is trusted: clotran's "Generated" rows rest on it.
   The translation becomes an ACL2 function from the generator's input
   (an ACL2 definition in the subset it takes) to fsyn's syntax, proved
   once: fsem running the emitted Fortran computes what the ACL2
   definition computes, a value or a bounds error, and terminates where
   it does. Then `acl2-fortran` prints that function's output and decides
   nothing itself. Every Generated row in clotran is then proved down to
   its Fortran text, and only gfortran/flang are trusted. Each construct
   the generator learns later (a new shim, a stobj field) lands with its
   case of this theorem. This is where the two projects meet.
   Done (lane-m2-generator, model/GEN.md): the inventory of what
   acl2-fortran translates; `gen.lisp`, the translation as an ACL2
   function (`g-module`) for the integer slice -- arithmetic, comparisons,
   if, lambda, calls, select, tail recursion as a loop -- and the source's
   meaning `a-ev`; `make check-gen`, which agrees with acl2-fortran's text
   on all 12 such functions of heapgn, vmfg and vmicg (345 lines); and
   `gen-cf.lisp`, fsem without fuel on call-free code (`fv-is-f-ev`,
   `fx-list-append`, `fx-is-f-ex`). The theorem is stated in GEN.md, not
   yet proved end to end. Proved toward it: `fx-is-f-ex` (statements, split
   by kind); `gen-names.lisp`, what g-expr's statements write and its code
   reads (`gs-ok-thm`); `gen-proof.lisp`, the invariants (em-ok, decl-ok)
   and g-expr's run proved for its symbol, quote, the-check, `<`-against-
   a-big-literal, primitive-call and argument-list cases; `gen-proof2.lisp`,
   the rest of g-expr's cases (if, implies, a lambda and its bindings) and
   the induction `ge-sem-thm`: every g-expr output runs (fx) to a-ev's
   value; `gen-cfout.lisp`, its output call-free (`g-expr-cf`);
   `gen-ret.lisp`, `gr-sem-thm`: g-ret's statements run to :return with
   "r" = a-ev's value, a case chain's SELECT taking the if chain's arm.
   g-expr now refuses a lambda with duplicate formals. `gen-fresh`,
   `gen-retout`: the temporaries distinct and apart from the formals, g-ret's
   output call-free; `gen-fn.lisp`, `g-fn-sem`: f-invoke of g-fn's output on
   int64 literals answers a-ev's value of the body, for call-free bodies;
   `gen-inst.lisp`: that, for 10 of the 12 checked functions of clotran
   (all but the two with loops), from what clotran's books hand over.
   `gen-disch.lisp`: for those 10, clotran's definitions (checked equal
   by check-gen) equal a-ev of their bodies under their guards, with no
   int64 overflow, so `<fn>-fortran-correct`: under the guard, on int64
   arguments, the generated procedure answers the ACL2 function's value.
   ex-aplook (clotran c2e8cc3c form) computes k - 1 only when k > req >= 0, so
   its theorem has no extra hypothesis (GEN.md).
   Layer 3 begun: `gen-call.lisp`, f-ev's frame agreement over fsem's
   clique with calls (`f-ev-agree`).
   Tail recursion proved: `gen-tail`, `gen-loop`, `gen-loop2`,
   `gen-loopfn`, `gen-loopthm`: `g-fn-sem-loop`, f-invoke of a
   tail-recursive function's DO loop answers a-ev's value, at any fuel
   past n * (size + 2), n a-ev's fuel (the source's self-calls only in
   tail position, `tail-only`; the function not named `if`).
   Done since: all 12 checked functions have `<fn>-fortran-correct`
   (hpg-size-class by g-fn-sem-loop, hpg-class-len with calls); stobjs
   for the st-plain subset (fields, arrays and the bounds error, if,
   let): `g-st-fn-sem` with no side condition on the translator's
   output, hpg-spush-fortran-correct its instance (model/GEN.md).
   4a begun: gen-stcall's sxc (CALL by an oracle, `sxc-ok-is-f-ex-list`
   under p-sorc) and gen-stcallst's `gst-callst` (a direct CALL, no stobj
   argument an update, under c-sorc and a-call-ok).
   4a continued: `g-st-fn-call` (the CALL from any caller frame and
   argument codes), `a-stc` (a-st with calls and the mv lambda, a-st on
   st-plain), p-sorc/c-sorc/a-call-ok proved for concrete oracles from a
   decidable `tab-ok` (gen-stdisch), and the functional instance dropping
   the oracle hypotheses (gen-stinst: `sxc-h-ok-is-f-ex-list`, `gst-callst-h`).
   Fuel monotonicity of a-ev/a-sx (gen-stmono); a-stc's call case is
   a-stcall (gen-stccall). 4b begun: g-sret against a-sx, call-free
   (gen-stret's `gsr-sem-thm`), the FUNCTION (gen-stretfn's
   `g-sret-fn-sem`), a-sx with calls (gen-stsxf), its fuel monotonicity
   (gen-sfmono); the code side of calls given the stobj under p-sforc
   (gen-sfx: svf-ok-is-f-ev, sxf-ok-is-f-ex-list) and gs-sem with the call case
   (gen-sfexp..gen-sfthm: gs-sem-holds-f, under sf-orc); both oracles
   discharged on a table (gen-sflits, gen-sfdisch, gen-sfinst:
   sxf-h-ok-is-f-ex-list, gs-sem-holds-h under the decidable sfd-ok only);
   hpg-next-tail and hpg-seq-op -fortran-correct, their hp_* callees proved over fsem's externs (:extern, :xcall on hs's "%ext"; gen-st-ntail, gen-st-ext: -fortran-correct-x, no procedure hypothesis past nt-finds);
   hpg-drain (the subroutine tail loop, gen-st-drain) and hpg-run-from-batch (an
   INTENT(OUT) result, gen-st-rfb) -fortran-correct under their CALLed callees'
   correctness (p-sorc-d, p-sorc-r), the externs a ghost component of hs;
   hpg-run-take (function calls in assignments, gen-st-take) under p-sorc-t.
   Left, in order: the rest of stobj calls and mv (4a: updates, dests, the
   mv lambda on sxc), the `hp_*` externs (4c step 3: gen-st emits :xcall, done; p-sorc-r discharged, hpg-run-from-batch-fortran-correct-x, gen-st-xrfb; p-sorc-t/-d left; model/GEN.md); values and the
   runtime shims (two lanes); then acl2-fortran prints g-module's output
   (and its lambda scoping, which leaks a binding to later siblings,
   fixed or shown harmless). About 6 lanes.
3. Theorem 4, the extended grammar's conservativity: every program the
   Fortran grammar accepts parses identically under Lemmis's. This is
   "any Fortran program is valid Lemmis", proved, not tested.
4. The reader, generated from the proved grammar books (as clotran's
   `src/f/gen/*` are, by its `scripts/acl2-fortran`): a `.lms` file to
   Clojure forms. flang's tree agrees; the program runs with gfortran's
   and flang's output; the fuzzer starts.
5. The `require` hook (below): Lemmis and clotran libraries usable from
   each other, both ways, from here on.
6. The first extension: `->>` pipelines over a lazy sequence. Each
   extension lands with its theorem 5 and 6 obligations.
7. `val`, `#[...]`, `#{...}`, `do x in coll`; the crossing.
8. Procedures and modules; `use` of a clotran namespace or package.
9. Error messages in Lemmis's own terms, with its lines; then docs.
10. FCVS, as far as it goes.

## The require hook

What makes Lemmis a library language and not a script runner: a `.lms`
file is a clotran namespace, so `(require 'my.solver)` from clotran loads
`my/solver.lms`, and a Lemmis file's `use my.helpers` loads
`my/helpers.cljf`, with no glue on either side. What is needed:

- **Resolution** (clotran, `Eval.f90`'s `classpath_find`): `lms` becomes
  the fourth extension, after `cljf`, `cljc`, `clj`, in every root and
  package directory. Two files for one lib (`a.cljf` beside `a.lms`)
  load the first, as `.cljc` beside `.clj` does now (DEVIATIONS 33).
- **Loading** (clotran's `load`): a `.lms` path is read by Lemmis's
  reader, not LispReader. Its forms go down the same path as any file's:
  analyzer, tree evaluator or VM, Vars interned in the file's namespace.
  The reader is loaded on first use, as `clotran.rt` is.
- **The namespace**: the file's module names it, and a file whose module
  is not its lib's name is refused as clj refuses a mismatched `ns`. A
  Lemmis `use` is `require` with `:refer`; a Clojure name is written as
  Names says.
- **Lines**: the reader's forms carry the `.lms` file's line and column
  metadata, so stack traces, the debugger and `clotran test` name Lemmis
  lines.
- **The index** (clotran, `index.cljf`'s `clojure-file?`, the LSP and
  hover): `.lms` files indexed through the same reader, so definitions,
  hover and completion work in every editor, and both directions jump
  across.
- **The compiler**: `compiler.cljf` takes a Lemmis namespace like any
  other, since what it gets is forms; a `.lms` library compiles to the
  same Fortran module a `.cljf` one does (tier 1 above).
- **Gates**: a language test requiring a `.lms` namespace from `.cljf`
  and a `.cljf` one from `.lms`, each calling, closing over and passing
  functions to the other; `check-index` over a mixed project; a fuzzer
  drawing a namespace written both ways and checking the two agree.
- **Proof**: resolution's order is a small model in clotran's ACL2 books
  (first root, then the extension order). Loading is the reader (theorem
  4's grammar, generated) followed by the desugaring (theorem 6), so a
  required Lemmis library means what its Fortran or Lemmis text says.

### A subroutine seen from clotran (2026-12-04)

A subroutine whose dummies are intent(in) scalars plus exactly one intent(out) scalar (no character) is also a function of
its inputs that returns the out value: `(s/divmod a b)` in clotran. Interpreted: a second arity of the defn
(emit.cljf proc-form); compiled: lemmis.fortran/interface writes module `m_fn` (m's functions re-exported, each such
subroutine as a function of the same name calling it) and clotran uses that module. Other shapes stay unreachable.
Test: test/to-clotran/cl_calls (polar, divmod), 2 mutation rules.

**cond_thread, cond_thread_last** (2026-12-04): the pure form of Clojure's `cond->`/`cond->>` (`cond_thread(x, test, f(args...), ...)`): each step is `if?(test, f(x, args...), x)`. A macro name cannot contain `->` (it lexes as two tokens), hence the spelling. x is written twice per step, so n steps grow as 2^n text; keep them few. `some->` has no meaning in tier A (a Fortran scalar is never nil). Tests in test/macro/case.lms with the built-in form in ref/.

### Accelerators, first slice: DO CONCURRENT (2026-12-04)

`lemmis.fortran --concurrent` (opt :concurrent) writes a DO as `do concurrent (i = a:b)` only when it is provably safe: no step, the body is
only element assignments b(i) = e, every read of an array the loop assigns is the same element b(i), every call an intrinsic, bounds do
not read assigned arrays. `i` is set after the loop to what a DO leaves (max(a, b + 1)). Anything else stays a DO. Fortran compilers
turn DO CONCURRENT into threads or GPU kernels (flang -fdo-concurrent-to-openmp, gfortran -ftree-parallelize-loops, nvfortran -stdpar);
OpenMP target, coarrays and the fixed-point reductions are the next slices. test/concurrent.bb (+ two-path oracle with LEMMIS_CONCURRENT=1), 3 mutation rules.

### Strings across the seam (2026-12-05)

clotran's pure path already lowers a string parameter (hint `^clotran.host.string`, not `^String`), so only Lemmis lacked the type: `:string` is now a seam type
(`character(len=*)` dummies of a Lemmis function that a clotran function may call; a character actual passed to a clotran function). Both directions are tested
(test/to-clotran/cl_calls slen, is_abc; test/multi/mu_cljf wlen). Not yet: a string RESULT in either direction (a Lemmis fixed-length character result is not exposed), bytes versus characters
for non-ASCII text (clotran counts UTF-8 characters, Fortran bytes; the tests are ASCII), records.

### The string type (2026-12-05)

`string :: s` (text Fortran rejects) is a Clojure-style string: `character(len=:), allocatable`, exact length. Fortran's `character` is untouched (fixed length, blank-padded
`==`). Comparison of two strings, or a string and a literal, is exact (compiled: private `lms_strcmp`, bytes; interpreted: Clojure `=`/`compare`); string against a
character variable is an error; `string(c)` widens. Seam: a string dummy is a clotran string parameter, exact on both sides (test/to-clotran: is_abc_exact vs is_abc).
Not yet: string dummies other than intent(in), string results of Lemmis functions seen from clotran, count/subs on strings, components and arrays of strings, UTF-8 characters (compare is by byte/ASCII).

### Derived types across modules (2026-12-05)

`use geo, only: point, norm1` (or plain `use geo`) brings a public derived type of another Lemmis module (a/b/c.lms under the file's own root): the reader reads
the used file's typedefs (lemmis.reader/imported-types; `private :: t` hides a type; only: and renames work on types), so both paths know the type;
compiled it is Fortran's own use. Interpreted values are keyword maps either way. Test: test/multi/mu_type, typer-errors/ty_private.
Next for records: a clotran defrecord imported the same way (its fields' hints give the components; a Lemmis type emitted as a real defrecord so clotran code sees one value).

### Records from clotran (2026-12-05)

A clotran file's `defrecord` is a Lemmis derived type: `use mu_rec.shapes, only: rect, area, grow` (or plain `use`) gives `type(rect)`, `rect(w, h)`, `r%w`,
and clotran functions that take or return the record are typed through its clotran type tag (:record/Rect). Fields are ^long (integer(8)) or ^double / no hint (real(8)), lower-case names only.
Compiled: clotran's `rect_t` is renamed to `rect` in the use (a real Fortran type shared by both sides, no conversion); interpreted: Lemmis values are keyword maps and clotran reads them by keyword.
Test: test/multi/mu_rec. Not yet: a Lemmis-defined type passed to a clotran function (clotran's purefort resolves record types only in its own file), a Lemmis type emitted as a real defrecord, records in arrays.

## A Lemmis record read by a clotran function (2026-12-05)

The other direction of "Records from clotran": a tier-A clotran function that looks up fields (`(:x p)`) of a public derived
type of a Lemmis module its ns requires is typed as that record. `lemmis.fortran/interface` now answers `:records` (public
types whose components are all integer(8) or real(8) scalars with lower-case names); `clotran.lmsface/external-records` hands
them to `purefort` and `tiers`, which type the parameter as `:record/point`, do not define the type, and `use mod, only: point`.
Lemmis's typer maps a derived type to the tag `:record/<name>` when it is not a clotran record. Interpreted nothing changes (a
keyword map). A clotran function builds one with `(g/->point x y)`: the Lemmis reader defines `->point` in the module's ns (a keyword map, its
components converted), and purefort emits the structure constructor `point(x, y)`; so a function may return it. The `_fn`
wrapper module re-exports the record types, and a clotran dep's text carries the Lemmis modules it calls (`:ext-text`), with a
module written twice kept once (`dedupe-modules`). Not done: a record with array or character components.

A `string` dummy may now be intent(out) or intent(inout) (a deferred-length allocatable; its actual must be a string variable, else a type error; interpreted, the written value replaces the actual whole: `lemmis.rt/out-s`, not the leftmost-characters rule of a fixed-length character). Test: `fortran-cases/str_out.lms`, `typer-errors/str_outarg.lms`.

A clotran function also calls a Lemmis function that returns a `string` (`interface` accepts a character(len=:) allocatable result): `test/multi/mu_str`. Test: `test/multi/mu_ext`; DEVIATIONS 100 in clotran.
