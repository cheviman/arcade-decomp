"""
Name:        faults.py
Description: C with a fault in it, one of each kind the reader (c11.py, flow.py, cpp.py) says, and C with none, some of it
             close to a fault: what tools/check_build.py --faults tries the reader with
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos
"""
HEAD = """#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct part { uint8_t kind; uint16_t size; const uint8_t *data; };
#pragma pack(push, 1)
struct packed { uint8_t kind; uint16_t size; uint32_t more; };
#pragma pack(pop)
enum colour { RED, GREEN, BLUE };
extern int counter;
int added(int one, int two);
void taken(uint8_t *bytes, size_t size);
void looked(const uint8_t *bytes);
"""
# (the kind, the code after HEAD, the computers that say it: all if none is named)
FAULTS = [
    ("syntax", "int f(void);\nint f(void) { return 1 }\n"),
    ("syntax", "void f(void);\nvoid f(void) { if (counter) { counter = 1; }\n"),
    ("syntax", "void f(void);\nvoid f(void) { break; }\n"),
    ("syntax", "int x; unknown_type y;\n"),
    ("undeclared", "int f(void);\nint f(void) { return countr; }\n"),
    ("implicit-function", "int f(void);\nint f(void) { return ad(1, 2); }\n"),
    ("implicit-int", "static x = 3;\nint f(void);\nint f(void) { return x; }\n"),
    ("redefinition", "void f(void);\nvoid f(void) { int a = 1; int a = 2; taken(NULL, (size_t)a); }\n"),
    ("redefinition", "struct part { int a; };\n"),
    ("redefinition", "enum other { RED };\n"),
    ("conflicting-types", "int added(int one, long long two);\n"),
    ("conflicting-types", "extern uint8_t counter;\n"),
    ("conflicting-types", "void g(void);\nstatic void g(void) { }\nvoid f(void);\nvoid f(void) { g(); }\n"),
    ("no-member", "int f(const struct part *p);\nint f(const struct part *p) { return p->length; }\n"),
    ("no-member", "size_t f(void);\nsize_t f(void) { return offsetof(struct part, length); }\n"),
    ("call-count", "int f(void);\nint f(void) { return added(1); }\n"),
    ("call-count", "int f(void);\nint f(void) { return added(1, 2, 3); }\n"),
    ("int-conversion", "void f(void);\nvoid f(void) { taken(16, 1); }\n"),
    ("int-conversion", "int f(char *p);\nint f(char *p) { return p; }\n"),
    ("incompatible-pointer", "void f(uint16_t *p);\nvoid f(uint16_t *p) { taken(p, 1); }\n"),
    ("incompatible-pointer", "uint8_t **f(void);\nuint8_t **f(void) { static uint8_t *a[2]; static const uint8_t *b[2]; "
     "(void)a; return b; }\n"),
    ("incompatible", "struct part f(void);\nstruct part f(void) { struct part p = { 0 }; int n = p; (void)n; return p; }\n"),
    ("incompatible", "int f(int a);\nint f(int a) { return a.x; }\n"),
    ("incompatible", "int f(struct part p);\nint f(struct part p) { return p + 1; }\n"),
    ("assign-const", "void f(const struct part *p);\nvoid f(const struct part *p) { p->kind = 1; }\n"),
    ("assign-const", "void f(const struct part *p);\nvoid f(const struct part *p) { *p->data = 1; }\n"),
    ("not-lvalue", "void f(int a);\nvoid f(int a) { a + 1 = 2; }\n"),
    ("void-value", "int f(void);\nint f(void) { int a = 0; a = taken(NULL, 0); return a; }\n"),
    ("incomplete", "struct hidden;\nstruct hidden thing;\n"),
    ("incomplete", "struct hidden;\nint f(struct hidden *p);\nint f(struct hidden *p) { return p->x; }\n"),
    ("static-assert", "_Static_assert(sizeof(struct packed) == 8, \"no\");\n"),
    ("static-assert", "_Static_assert(offsetof(struct part, size) == 1, \"no\");\n"),
    ("static-assert", "_Static_assert(sizeof(struct part) == 16, \"no\");\n", {"32"}),
    ("static-assert", "_Static_assert(sizeof(long) == 8, \"no\");\n", {"windows", "mingw", "32"}),
    ("duplicate-case", "int f(int a);\nint f(int a) { switch (a) { case 1: return 1; case 1: return 2; } return 0; }\n"),
    ("label-declaration", "int f(int a);\nint f(int a) { switch (a) { case 1: int b = a; return b; } return 0; }\n"),
    ("label-end", "void f(int a);\nvoid f(int a) { if (a) goto out; counter = 1; out: }\n"),
    ("undefined-label", "void f(void);\nvoid f(void) { goto out; }\n"),
    ("not-constant", "static int a = 3;\nstatic int b = a + 1;\nint f(void);\nint f(void) { return a + b; }\n"),
    ("not-constant", "int f(int a, int b);\nint f(int a, int b) { switch (a) { case b: return 1; } return 0; }\n"),
    ("vla", "int f(int n);\nint f(int n) { int a[n]; a[0] = 1; return a[0]; }\n"),
    ("vla", "static const int SIZE = 4;\nstatic int a[SIZE];\nint f(void);\nint f(void) { return a[0]; }\n"),
    ("extension", "static struct part p = { };\nint f(void);\nint f(void) { return p.kind; }\n"),
    ("extension", "int f(int a);\nint f(int a) { return a ?: 1; }\n"),
    ("extension", "int f(int a);\nint f(int a) { switch (a) { case 1 ... 3: return 1; } return 0; }\n"),
    ("extension", "int f(int a);\nint f(int a) { return ({ a + 1; }); }\n"),
    ("extension", "struct none { };\n"),
    ("extension", "size_t f(const struct part *p);\nsize_t f(const struct part *p) { return sizeof(__typeof__(*p)); }\n"),
    ("pointer-arith", "void *f(void *p);\nvoid *f(void *p) { return p + 1; }\n"),
    ("missing-include", "#include \"not_there.h\"\n"),
    ("hash-error", "#if 1\n#error \"no\"\n#endif\n"),
    ("init-excess", "static const uint8_t a[2] = { 1, 2, 3 };\nint f(void);\nint f(void) { return a[0]; }\n"),
    ("init-excess", "static const char a[2] = \"abc\";\nint f(void);\nint f(void) { return a[0]; }\n"),
    ("return-value", "int f(void);\nint f(void) { return; }\n"),
    ("return-value", "void f(void);\nvoid f(void) { return 1; }\n"),
    ("inline-linkage", "inline int g(void) { return 1; }\n"),
    ("link-missing", "static int g(void);\nint f(void);\nint f(void) { return g(); }\n"),
    ("library-name", "int index(int a);\nint index(int a) { return a; }\n"),
    ("discarded-qualifiers", "void f(const uint8_t *p);\nvoid f(const uint8_t *p) { taken(p, 1); }\n"),
    ("discarded-qualifiers", "uint8_t *f(const struct part *p);\nuint8_t *f(const struct part *p) { return p->data; }\n"),
    ("overflow", "uint8_t f(void);\nuint8_t f(void) { return 256; }\n"),
    ("overflow", "int f(void);\nint f(void) { return 0x7FFFFFFF + 1; }\n"),
    ("shift-count", "uint32_t f(uint32_t a);\nuint32_t f(uint32_t a) { return a << 32; }\n"),
    ("div-by-zero", "int f(int a);\nint f(int a) { return a / 0; }\n"),
    ("macro-redefined", "#define SIZE 1\n#define SIZE 2\n"),
    ("distinct-pointers", "bool f(uint8_t *a, uint16_t *b);\nbool f(uint8_t *a, uint16_t *b) { return a == b; }\n"),
    ("pointer-integer", "bool f(uint8_t *a);\nbool f(uint8_t *a) { return a == 0x4000; }\n"),
    ("pointer-integer", "bool f(uint8_t *a);\nbool f(uint8_t *a) { return a > 0; }\n"),
    ("pointer-sign", "void f(int8_t *a);\nvoid f(int8_t *a) { taken(a, 1); }\n"),
    ("int-to-pointer", "void *f(uint32_t a);\nvoid *f(uint32_t a) { return (void *)a; }\n", {"linux", "windows", "mingw", "big"}),
    ("pointer-to-int", "uint16_t f(void *a);\nuint16_t f(void *a) { return (uint16_t)a; }\n"),
    ("return-type", "int f(int a);\nint f(int a) { if (a) return 1; }\n"),
    ("return-type", "int f(int a);\nint f(int a) { switch (a) { case 0: return 1; case 1: return 2; } }\n"),
    ("return-type", "int f(int a);\nint f(int a) { while (a) { if (a == 2) return 1; a--; } }\n"),
    ("uninit", "int f(void);\nint f(void) { int a; return a; }\n"),
    ("uninit", "int f(void);\nint f(void) { int a; a++; return a; }\n"),
    ("uninit", "int f(void);\nint f(void) { struct part p; return p.kind; }\n"),
    ("maybe-uninit", "int f(int b);\nint f(int b) { int a; if (b) a = 1; return a; }\n"),
    ("maybe-uninit", "int f(int b);\nint f(int b) { int a; switch (b) { case 1: a = 1; break; case 2: a = 2; } return a; }\n"),
    ("maybe-uninit", "int f(int b);\nint f(int b) { int a; for (int n = 0; n < b; n++) a = n; return a; }\n"),
    ("maybe-uninit", "int f(int b);\nint f(int b) { int a; if (b) goto out; a = 1; out: return a; }\n"),
    ("unused-variable", "void f(void);\nvoid f(void) { int a; }\n"),
    ("unused-variable", "static int a;\n"),
    ("unused-but-set", "void f(void);\nvoid f(void) { int a; a = 1; }\n"),
    ("unused-function", "static void g(void) { }\n"),
    ("unused-label", "void f(void);\nvoid f(void) { out: counter = 1; }\n"),
    ("unused-value", "void f(int a);\nvoid f(int a) { a == 1; }\n"),
    ("unused-result", "void f(FILE *a, char *b);\nvoid f(FILE *a, char *b) { fread(b, 1, 1, a); }\n"),
    ("parentheses", "int f(int a, int b, int c);\nint f(int a, int b, int c) { return a || b && c; }\n"),
    ("parentheses", "int f(int a, int b);\nint f(int a, int b) { return a & b == 1; }\n"),
    ("parentheses", "int f(int a, int b);\nint f(int a, int b) { return a << b + 1; }\n"),
    ("parentheses", "int f(int a, int b);\nint f(int a, int b) { if (a = b) return 1; return 0; }\n"),
    ("dangling-else", "int f(int a, int b);\nint f(int a, int b) { if (a) if (b) return 1; else return 2; return 0; }\n"),
    ("logical-not", "int f(int a, int b);\nint f(int a, int b) { return !a == b; }\n"),
    ("format", "void f(uint64_t a);\nvoid f(uint64_t a) { printf(\"%d\\n\", a); }\n"),
    ("format", "void f(size_t a);\nvoid f(size_t a) { printf(\"%lu\\n\", a); }\n", {"windows", "mingw", "32"}),
    ("format", "void f(int a);\nvoid f(int a) { printf(\"%d %d\\n\", a); }\n"),
    ("format", "void f(int a);\nvoid f(int a) { printf(\"%s\\n\", a); }\n"),
    ("address", "int f(void);\nint f(void) { static int a[2]; if (a) return 1; return 0; }\n"),
    ("address", "bool f(int a);\nbool f(int a) { return &a == NULL; }\n"),
    ("sequence", "int f(int a);\nint f(int a) { a = a++; return a; }\n"),
    ("sequence", "int f(int a);\nint f(int a) { return added(a++, a); }\n"),
    ("char-subscripts", "int f(const int *a, char b);\nint f(const int *a, char b) { return a[b]; }\n"),
    ("switch-enum", "int f(enum colour a);\nint f(enum colour a) { switch (a) { case RED: return 1; case BLUE: return 2; } return 0; }\n"),
    ("missing-braces", "static const struct part a[1] = { 1, 2, NULL };\nint f(void);\nint f(void) { return a[0].kind; }\n"),
    ("return-local", "const uint8_t *f(void);\nconst uint8_t *f(void) { uint8_t a[2] = { 0 }; return a; }\n"),
    ("return-local", "const uint8_t *f(int b);\nconst uint8_t *f(int b) { uint8_t a[2][2] = { { 0 } }; return &a[b][1]; }\n"),
    ("array-bounds", "int f(void);\nint f(void) { static int a[2]; return a[2]; }\n"),
    ("noreturn-returns", "_Noreturn void f(void);\n_Noreturn void f(void) { counter = 1; }\n"),
    ("unknown-pragma", "#pragma something\n"),
    ("extern-init", "extern int other = 1;\n"),
    ("scoped-struct", "void g(struct nowhere *p);\n"),
    ("case-range", "int f(uint8_t a);\nint f(uint8_t a) { switch (a) { case 256: return 1; } return 0; }\n"),
    ("packed-address", "uint16_t *f(struct packed *p);\nuint16_t *f(struct packed *p) { return &p->size; }\n"),
    ("comment", "/* one /* two */\n"),
    ("sign-order", "bool f(int a, uint32_t b);\nbool f(int a, uint32_t b) { return a < b; }\n"),
    ("sign-compare", "bool f(int a, uint32_t b);\nbool f(int a, uint32_t b) { return a == b; }\n"),
    ("msvc-minus", "uint32_t f(uint32_t a);\nuint32_t f(uint32_t a) { return -a; }\n", {"windows"}),
    ("msvc-narrow", "uint32_t f(size_t a);\nuint32_t f(size_t a) { return a; }\n", {"windows"}),
    ("msvc-truncated", "int8_t f(void);\nint8_t f(void) { return 0xFF; }\n", {"windows"}),
    ("narrow", "uint8_t f(int a);\nuint8_t f(int a) { return a; }\n", {"windows"}),
    ("unused-parameter", "void f(int a);\nvoid f(int a) { }\n"),
    ("type-limits", "bool f(uint8_t a);\nbool f(uint8_t a) { return a > 255; }\n"),
    ("type-limits", "bool f(uint32_t a);\nbool f(uint32_t a) { return a >= 0; }\n"),
    ("type-limits", "bool f(int a);\nbool f(int a) { return (a & 0x0F) == 0x10; }\n"),
    ("fallthrough", "int f(int a);\nint f(int a) { switch (a) { case 1: counter = 1; case 2: counter = 2; return 1; } return 0; }\n"),
    ("missing-field", "static const struct part a = { 1, 2 };\nint f(void);\nint f(void) { return a.kind; }\n"),
    ("empty-body", "void f(int a);\nvoid f(int a) { if (a); counter = 1; }\n"),
    ("unreachable", "int f(void);\nint f(void) { return 1; counter = 1; }\n"),
    ("cast-qual", "uint8_t *f(const uint8_t *a);\nuint8_t *f(const uint8_t *a) { return (uint8_t *)a; }\n"),
    ("missing-prototypes", "int f(void) { return 1; }\n"),
    ("strict-prototypes", "int f();\n"),
    ("null-read", "int f(void);\nint f(void) { return *(int *)NULL; }\n"),
    ("macro-name", "int f(int linux);\nint f(int linux) { return linux; }\n", {"linux", "mingw", "big", "32"}),
    ("syntax", "int max(int a, int b);\nint max(int a, int b) { return a > b ? a : b; }\n", {"windows"}),
    ("undef", "#if NOWHERE\n#endif\n"),
]
SOUND = """
#define LIST(X) X(one, 1) X(two, 2)
#define AS_ENUM(name, value) name = value,
#define TEXT(a) #a
#define PASTED(a, b) a##b
enum { LIST(AS_ENUM) three };
_Static_assert(three == 3, "3");
_Static_assert(sizeof(struct packed) == 7, "7");
_Static_assert(offsetof(struct packed, more) == 3, "3");
_Static_assert(sizeof(TEXT(a b)) == 4, "4");
_Static_assert((uint8_t)-1 == 255 && (int8_t)0xFF == -1 && 7 / -2 == -3 && -7 % 3 == -1, "numbers");
_Static_assert(sizeof(1u + 1) == 4 && 'a' == 97 && '\\n' == 10 && 010 == 8, "more numbers");
static const uint8_t PASTED(li, st)[] = { [2] = 5, 6 };
_Static_assert(sizeof(list) == 4, "4");
static const char *const words[] = { "a", "b" "c" };
static const struct part parts[2] = { { 1, 2, list }, { .size = 3, .data = &list[1] } };
typedef int (*does)(int, int);
static const does table[] = { added, added };
const uint8_t *behind(const struct part **p, int a);
const uint8_t *behind(const struct part **p, int a)
{
	return &p[a][1].data[a];
}
int f(int a, uint8_t b, struct part *p);
int f(int a, uint8_t b, struct part *p)
{
	int x, y;
	uint8_t bytes[4];
	uint16_t half = (uint16_t)(b << 8 | b);

	if (a)
		x = 1;
	else
		x = 2;
	switch (a)
	{
	case 0:
		y = 1;
		break;
	case 1:
		/* falls through */
	case 2:
		x++;
		/* falls through */
	default:
		y = 2;
	}
	for (size_t n = 0; n < sizeof(bytes); n++)
		bytes[n] = (uint8_t)n;
	taken(bytes, sizeof(bytes));
	taken(NULL, 0);
	looked(p->data);
	looked(bytes);
	looked((const uint8_t[]){ 1, 2 });
	*p = parts[a & 1];
	*p = (struct part){ 1, 2, NULL };
	p->kind += b;
	p->kind |= 1;
	b = p ? 1 : 0;
	if (p != NULL && p->kind < 3 && (a = added(a, b)) != 0)
		goto out;
	do
	{
		int inner;

		if (!table[0](1, 2))
			continue;
		inner = x;
		x = inner + (int)strlen(words[a & 1]);
	} while (x < 4);
	printf("%s %d %u %c %5.2f %%\\n", words[0], x, (unsigned)half, 'a', 1.0);
	for (;;)
	{
		if (x++ > 3)
			break;
	}
	while (true)
	{
		if (x-- < 0)
			return y;
	}
out:
	return b < 1u ? x : (int)(p - &parts[0]);
}
_Noreturn void stopped(void);
_Noreturn void stopped(void)
{
	exit(1);
}
int g(enum colour c);
int g(enum colour c)
{
	switch (c)
	{
	case RED: return 1;
	case GREEN: return 2;
	case BLUE: return 3;
	}
	stopped();
}
"""
