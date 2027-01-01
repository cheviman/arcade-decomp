/* What C's own <stdio.h> has */
#ifndef C_READER_STDIO_H
#define C_READER_STDIO_H
#include <stddef.h>
#include <stdarg.h>
typedef struct c_reader_file FILE;
extern FILE *c_reader_streams[3];
#define stdin (c_reader_streams[0])
#define stdout (c_reader_streams[1])
#define stderr (c_reader_streams[2])
#define EOF (-1)
#define SEEK_SET 0
#define SEEK_CUR 1
#define SEEK_END 2
#define FILENAME_MAX 260
#define BUFSIZ 512
FILE *fopen(const char *path, const char *mode);
int fclose(FILE *file);
int fflush(FILE *file);
size_t fread(void *to, size_t size, size_t count, FILE *file);
size_t fwrite(const void *from, size_t size, size_t count, FILE *file);
int fseek(FILE *file, long offset, int from);
long ftell(FILE *file);
void rewind(FILE *file);
int feof(FILE *file);
int ferror(FILE *file);
int fgetc(FILE *file);
int getc(FILE *file);
int ungetc(int value, FILE *file);
int fputc(int value, FILE *file);
int putc(int value, FILE *file);
int putchar(int value);
char *fgets(char *to, int size, FILE *file);
int fputs(const char *text, FILE *file);
int puts(const char *text);
int printf(const char *format, ...);
int fprintf(FILE *file, const char *format, ...);
int sprintf(char *to, const char *format, ...);
int snprintf(char *to, size_t size, const char *format, ...);
int scanf(const char *format, ...);
int sscanf(const char *text, const char *format, ...);
int fscanf(FILE *file, const char *format, ...);
int vprintf(const char *format, va_list list);
int vfprintf(FILE *file, const char *format, va_list list);
int vsnprintf(char *to, size_t size, const char *format, va_list list);
int remove(const char *path);
int rename(const char *from, const char *to);
void perror(const char *text);
#endif
