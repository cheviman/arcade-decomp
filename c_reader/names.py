"""
Name:        names.py
Description: names a program of C can not take for its own: the functions of the C library and the ones GCC knows by itself,
             and what the system's headers define as macros
Version:     0.1.0
Created:     31-12-2026
Modified:    31-12-2026
Author:      Sebastian Toyos
"""
STANDARD = """
abort abs acos acosh aligned_alloc asctime asin asinh atan atan2 atanh atexit atof atoi atol atoll bsearch btowc cabs calloc
carg cbrt ceil cexp cimag clearerr clock clog conj copysign cos cosh cpow cproj creal csin csqrt ctan ctime difftime div erf erfc
exit exp exp2 expm1 fabs fclose fdim feclearexcept feof ferror fflush fgetc fgetpos fgets fgetwc floor fma fmax fmin fmod fopen
fprintf fputc fputs fread free freopen frexp fscanf fseek fsetpos ftell fwide fwprintf fwrite getc getchar getenv gmtime hypot
ilogb isalnum isalpha isblank iscntrl isdigit isgraph islower isprint ispunct isspace isupper isxdigit labs ldexp ldiv lgamma llabs
lldiv llrint llround localeconv localtime log log10 log1p log2 logb longjmp lrint lround malloc mblen mbstowcs memchr memcmp memcpy
memmove memset mktime modf nan nearbyint nextafter perror pow printf putc putchar puts qsort quick_exit raise rand realloc
remainder remove remquo rename rewind rint round scalbn scanf setbuf setjmp setlocale setvbuf signal sin sinh snprintf sprintf sqrt
srand sscanf strcat strchr strcmp strcoll strcpy strcspn strerror strftime strlen strncat strncmp strncpy strpbrk strrchr strspn
strstr strtod strtof strtok strtol strtold strtoll strtoul strtoull strxfrm system tan tanh tgamma time tmpfile tmpnam tolower
toupper trunc ungetc va_arg va_end va_start vfprintf vprintf vsnprintf vsprintf wcslen wctomb wmemcpy
"""
# what GCC knows by itself with -std=gnu11, and what a libc has with no underscore before it
KNOWN = """
alloca bcmp bcopy bzero dcgettext dgettext drem exp10 ffs ffsl ffsll finite gamma gettext index isascii isinf isnan j0 j1 jn y0 y1
yn lgamma_r mempcpy pow10 putchar_unlocked puts_unlocked rindex scalb signbit significand sincos stpcpy stpncpy strcasecmp strdup
strfmon strncasecmp strndup toascii execl execv fork access brk chdir close connect creat dup dup2 environ fsync kill link listen
lseek nice open pause pipe poll read readlink recv send select sleep socket stat step swab sync tell truncate ttyname
umask unlink usleep wait write accept bind bind alarm acct daemon error getopt getpid getw putw random srandom sigpause sbrk timezone
tzname optarg daylight
"""
WINDOWS = """
cprintf cputs cscanf getch getche kbhit putch itoa ltoa ultoa strupr strlwr strrev strset strnset stricmp strnicmp filelength eof
"""
LIBRARY = set(STANDARD.split()) | set(KNOWN.split()) | set(WINDOWS.split())
# what may be a macro of some system's header (or of the compiler's: linux, unix) where the C has a name of its own
MACROS = set("""
linux unix i386 sun vax mips arm near far small hyper interface IN OUT OPTIONAL min max major minor makedev errno assert stdin
stdout stderr EOF NULL BUFSIZ TRUE FALSE ERROR DELETE CONST VOID DOMAIN OVERFLOW UNDERFLOW SING PLOSS TLOSS HUGE BIG_ENDIAN
LITTLE_ENDIAN BYTE_ORDER environ _B _C _D _L _N _P _S _U _X signals slots emit pascal cdecl except leave try finally
""".split())
# the ones no header has to be asked for: GCC's own, with -std=gnu11 (what CMake gives it); and MSVC's <stdlib.h>, before a (
ALWAYS = {False: {"linux", "unix", "i386"}, True: {"min", "max"}}
