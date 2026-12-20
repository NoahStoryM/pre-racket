#lang scribble/manual
@(require (for-label racket/base pre-racket))

@title{PreRacket}
@defmodulelang[pre-racket]

PreRacket is a linear systems language that compiles to WebAssembly.
The @tt{pre-racket} and @tt{pre-racket/base} languages provide the user
surface; @tt{pre-racket/kernel} exposes the core forms. Running a program
with @exec{racket program.rkt} writes WebAssembly text (WAT).

Host Racket programs can use @racket[compile-pre-racket] from @racketmodname[pre-racket].
@defthing[compile-pre-racket procedure?]{
Accepts a list of source forms as syntax objects and returns WAT as a string.
The optional @racket[#:tier] selects @racket['main] (default), @racket['base],
or @racket['kernel]; @racket[#:opt?] controls optimization. The compiler also
provides entry points for checked and lowered forms.
}

See the @hyperlink["https://github.com/NoahStoryM/pre-racket"]{repository guide}
for the language forms, examples, and compiler interfaces.

@section{Packages}

The @tt{pre-racket} package installs the library and this manual;
@tt{pre-racket-lib} alone suffices for the language readers and compiler.
Install @tt{pre-racket-test} separately for the test suite, example sources,
and checked-in WAT fixtures.
